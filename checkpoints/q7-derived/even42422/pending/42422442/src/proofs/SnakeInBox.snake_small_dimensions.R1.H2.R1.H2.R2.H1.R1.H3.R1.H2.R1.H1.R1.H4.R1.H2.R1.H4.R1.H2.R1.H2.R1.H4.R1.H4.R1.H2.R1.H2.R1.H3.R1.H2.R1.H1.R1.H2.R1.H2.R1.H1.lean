import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 9076689888258703278118) (lf 57349)) (node (lf 130304007577741) (lf 1080981571400237142) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1117010368754532424) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1153003977374351372) (lf 15906726091) (lf 15906726091))) (node (node (lf 7305658333200028598407) (lf 3293529) (lf 1153035866164822072) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 16643637264) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 1130484879860072462) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792527921232) (lf 828759097989333006) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12147925139) (lf 1335312) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 786496) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1153029266679037972) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125905692565637) (lf 136351522775092) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130534364192292972) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719069) (lf 1153012775078117412) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335431) (lf 3359023) (lf 101166881636408) (lf 1335431)) (node (lf 97318524510375) (lf 11543085072) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 1080976068271931468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1153022669072302092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3228003) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 109962706092076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1130504671472320532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057660081) (lf 882783598196326414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 131955086458956) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 138001058037816) (lf 1810637) (lf 1810637)) (node (lf 140204444672231) (lf 738672808166719510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416508069) (lf 109962102112320) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 8855337974269622157364) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7305586267904576503816) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388959) (lf 882795692824231972) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1071965574777389126) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 95662746484752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523123217) (lf 138001057775643) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298226494919463764140) (lf 8559955861018387841038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 3482023) (lf 1044943972181147718) (lf 13758472325)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1130512368188047382) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 140747018534926) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515669) (lf 1597518) (lf 1515669) (lf 1515669)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 1130534361507938372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957162926262) (lf 882802294054748182) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637881009) (lf 112155421147203) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614661) (lf 136351656296502) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1153022668803866632) (lf 16040911015) (lf 16040911015)) (node (lf 141304291852528) (lf 1153035864822644772) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 140753059053672) (lf 4764803079)) (node (lf 1482805) (lf 963880277192015888) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 1130533257969762312) (lf 14027423944) (lf 14027423944)) (node (lf 140203907735727) (lf 7305649321597894688782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023080250851340) (lf 3375485) (lf 140753058463832) (lf 1225023080250851340)) (node (lf 499755) (lf 12214337590) (lf 499755) (lf 499755)) (node (lf 1549291054346960968) (lf 1130531060825522212) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104664576181) (lf 7305658332095684329492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 783720899605282860) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1130534362313244752) (lf 1990887) (lf 1990887)) (node (lf 1153058410315186360) (lf 8707754997987748134934) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15772016811) (lf 131948912164931) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1135019264605519936) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 8781587002582412951560) (lf 16712016103) (lf 16712016103)) (node (lf 3260681) (lf 7674674288259443916838) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 8707800042780114944038) (lf 155655)) (node (lf 6936768500368374268044) (lf 1135024766928781398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1144024264971386952) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613))) (node (node (lf 9740205138888510980100) (lf 3440987) (lf 1153051259327840312) (lf 9740205138888510980100)) (node (lf 9002857885867424759972) (lf 1135023662652096528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 138000521609230) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107185) (lf 96766553423886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220741) (lf 109955994902544) (lf 1220741) (lf 1220741)) (node (lf 8389140541) (lf 17046683712) (lf 8389140541) (lf 8389140541)) (node (lf 1126021967398977738) (lf 138001998282822) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260727) (lf 936830092259754004) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10847144912193109418018) (lf 900827140072210486) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023044231) (lf 9371765740242601426990) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 140754334629998) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345000124) (lf 96768029818916) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3391797) (lf 891820490170613828) (lf 1597579)) (node (lf 97318524477583) (lf 524304) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 116554675683406) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 9076734909961325903884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3260777) (lf 1044942872669519940) (lf 11476787339)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 137998642118676) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 7674737325460087685134) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 14227767374) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 136905775440055) (lf 792724803948953622) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11879637129) (lf 117660831105088) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 7822338320538517733428) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 7305649318299359805448) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106302) (lf 891802892078989348) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1044949474571255888) (lf 13221568645)) (node (lf 16174686383) (lf 1135006070465789968) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 7231799294908138962958) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25839664226315) (lf 3228021) (lf 1153049061244076102) (lf 25839664226315)) (node (lf 171528109367348) (lf 138550143057966) (lf 171528109367348) (lf 171528109367348)) (node (lf 999917328870719638) (lf 1130533258909286422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 9076870019049658892302) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 786467) (lf 221203) (lf 221203)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 1130517868967493702) (lf 827427) (lf 827427)) (node (lf 136905775554745) (lf 1044931880640380950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044936280432230564) (lf 112163273048140) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147913) (lf 1080963973644025910) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8560172030501967134728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 9076843009546522525732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1108016362028974190) (lf 2617434119)) (node (lf 64325255864357) (lf 1135017065582231568) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 140754333794312) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 9076536752677232869390) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 3473789) (lf 9076861061328427384936) (lf 1543675923)) (node (lf 516123) (lf 116560447045686) (lf 516123) (lf 516123)) (node (lf 761883) (lf 1130538757407031332) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 936845489449074708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078338053) (lf 94568939520044) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 140754334384208) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 936831191771381782) (lf 1040507) (lf 1040507))) (node (node (lf 11068316684945203691532) (lf 139651063988302) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710789) (lf 136353669611584) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 1062924286098604040) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 882796792335859750) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1153035864956862502) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 131954482479200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 954875276826361932) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1153011673955860492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188989885118226436) (lf 3375457) (lf 891820484265033796) (lf 1188989885118226436)) (node (lf 9002857885867424645268) (lf 136355548889104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 78071231373326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 7231952417295469838350) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408773) (lf 116553870237712) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 13422559304) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 138004548419692) (lf 8389402717) (lf 8389402717)) (node (lf 13798732086116386390102) (lf 9076861015148939018260) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 11745419399) (lf 963877534855512118) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 1080959575597514798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 792710509358055432) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529118) (lf 7231952429390097743908) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3178809) (lf 1062957276011003972) (lf 1089541)) (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 1080980466318442580) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 1153051256375050252) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 3244397) (lf 140750642413636) (lf 42334217707533)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1130537656821645332) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445818463007429755056) (lf 8781541969884674048014) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963870385950048390) (lf 1335360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139650796011694) (lf 2031694) (lf 139650796011694) (lf 139650796011694)) (node (lf 8523604047) (lf 936856480001851419) (lf 8523604047) (lf 8523604047)) (node (lf 140204310323415) (lf 747680007421476886) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637733513) (lf 954873077803057187) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745221) (lf 1080962874132398132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1153012773199069192) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002361) (lf 9076689887159191650340) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 1107999869354557520) (lf 11074183301)) (node (lf 7717969971) (lf 112155286831120) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 1130504670667014152) (lf 53331750395921) (lf 53331750395921)) (node (lf 61030076637231) (lf 8707538820807587446798) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9597698182) (lf 3162487) (lf 1044949469739286608) (lf 9597698182)) (node (lf 1515703) (lf 112162266251316) (lf 1515703) (lf 1515703)) (node (lf 9076798001593970114710) (lf 140754333909014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 6124994653782087483412) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1548429) (lf 16107462768) (lf 1548429) (lf 1548429)) (node (lf 1613893) (lf 16912449632) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1130534361642156102) (lf 942147) (lf 942147)) (node (lf 141303956283625) (lf 1107982275423682582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044936280432214152) (lf 116553870327875) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249747652) (lf 109956397858880) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040712) (lf 8560181037701221892104) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 891809494383247398) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 7305793459875714990136) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 112156629106704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 138000521592844) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 7305658328797149446158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 16644489270) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 1130511269750145062) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 1071953478270435348) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348927598900822020) (lf 107214061289518) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 7896125292435443646508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 138005084799064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 792724804888477732) (lf 2056435) (lf 2056435))) (node (node (lf 11068532865973856010252) (lf 116561319559252) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 136355548889152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081641) (lf 140746615881736) (lf 16712081641) (lf 16712081641)) (node (lf 3358995) (lf 9076680881059448520742) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1153055656166457382) (lf 1335429)) (node (lf 61026049777679) (lf 139646433230915) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 136353132691532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 96766419206156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1122437) (lf 3514795) (lf 9002902928456405270596) (lf 1122437)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 8560117990604973473806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670933) (lf 131952334995472) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 13690847308) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 17181925552) (lf 14832804045) (lf 14832804045)) (node (lf 13798732086115580952630) (lf 6789140491931134230550) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100617059360903) (lf 1080971125167358006) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 900818886352961588) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1152999579059339272) (lf 16443547813) (lf 16443547813)) (node (lf 141304358953199) (lf 9076626836764408348708) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 936857585956028486) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 2031632) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 136355548889184) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 792714907807285262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 936857580050448454) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 11677466670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1130494776001740822) (lf 135804116164807) (lf 135804116164807)) (node (lf 111830139851395719213236274) (lf 8560226076996030562318) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237129) (lf 13691543628) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 14227865684) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 107760394633284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363734) (lf 9002758787979561713686) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416491657) (lf 1080973869248479299) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 1117002670965063734) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 140749300629512) (lf 15638257863) (lf 15638257863)) (node (lf 1157564759124410608) (lf 8707800041680603316260) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1105927) (lf 3162439) (lf 130853695766616) (lf 1105927)) (node (lf 12282388627) (lf 16643522576) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 74772696489992) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 6125057700878335901710) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 3342711) (lf 1153049061915164752) (lf 9346855575561)) (node (lf 16711622837) (lf 131953475846196) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 1130511269615927332) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028083) (lf 6789140490831622602772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 2031811) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 138002668650576) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284712) (lf 1153029266813255702) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745468587) (lf 10939531342) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 112155421147200) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803303) (lf 1153030365385375752) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 1071953479478394918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 134702322573461) (lf 1144026463994478608) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8707610878401625505806) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243022085866012676) (lf 3539327) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564843) (lf 13690830912) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513108) (lf 1153022669609173012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12148056197) (lf 900818892459933748) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1117010366875484204) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258181) (lf 1130534363923857512) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 7674593222366639472676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103915728511141) (lf 1144030862041055299) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 963880277192065096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 1153055654153191432) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 8560181054193896308774) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1153030367398641702) (lf 155653)) (node (lf 130304812884133) (lf 136353804476502) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 9298122893429356281928) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122313) (lf 3342681) (lf 140749837107256) (lf 1122313)) (node (lf 134702859460773) (lf 139646433083408) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076869) (lf 1130485979371716622) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192107241) (lf 882802293517877262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 548880) (lf 14295408787) (lf 14295408787)) (node (lf 1126004373065187498) (lf 16107044928) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 140754334040102) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 7674737328758622568468) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526040113556504708) (lf 136351521988660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 819750796135940142) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 141304224522429) (lf 828759099465728036) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597575) (lf 3408175) (lf 1062950678941237304) (lf 1597575)) (node (lf 97318524510351) (lf 11677319184) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806791) (lf 1117024662674341964) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 1153029266142167052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3342691) (lf 8707800059272789360708) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 1130511268542185492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419314385) (lf 8560172033800502018062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1252047979033059334) (lf 11543273516) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8523358271) (lf 16644669516) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 1130531062167699512) (lf 2072797) (lf 2072797)) (node (lf 140204444672215) (lf 8560027923010472411158) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11208532105) (lf 112155286855744) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1117002670830846004) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 675614716802023432) (lf 7986815079) (lf 7986815079)) (node (lf 140204310388927) (lf 8560172045895129923620) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1107994371796418630) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 136351119163408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 1130480481410842632) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 6051207674188580175886) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758734477) (lf 3539313) (lf 1098987168514900038) (lf 13758734477)) (node (lf 35737953558581) (lf 11677728814) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 1130517865746268182) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880243) (lf 1153049057485979662) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416360585) (lf 14228414548) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 14362083414) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 891809493309505558) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15637815433) (lf 954875276826345539) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147973) (lf 8855401025763917086774) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959)) (node (lf 141304157634800) (lf 1044925280483475492) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1099008063262589036) (lf 1543626759)) (node (lf 31339638579237) (lf 109957605818384) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 1130534357481406472) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773485231) (lf 7674584203072756809742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851336) (lf 3391869) (lf 1108015258624950360) (lf 1225023080250851336)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1130533259848810532) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 7674593213570546450452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 7379508371979579588652) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1098992666072973339) (lf 1892547) (lf 1892547)) (node (lf 1153058410180968632) (lf 8781541974282720559126) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1417261) (lf 131954482479182) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 116553870327872) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 9076734907762302648328) (lf 15638257865) (lf 15638257865)) (node (lf 3293449) (lf 1153022670817132582) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 8781587019075087368230) (lf 286727)) (node (lf 8707709976289488486564) (lf 1144031966183538774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 9298239987019668127816) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 7674584201973245181964) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 1153052358839484472) (lf 9740205138888510980100)) (node (lf 9002857885867424759956) (lf 1144030862041055248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045637) (lf 1130504671069667342) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363561) (lf 1044931880103510030) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1482901) (lf 109955995164688) (lf 1482901) (lf 1482901)) (node (lf 4094074925) (lf 112163608428616) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 138002669371472) (lf 1810525) (lf 1810525)) (node (lf 65428660084791) (lf 9002947938064399990804) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10847144907794593103878) (lf 954863187500105782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 7896107279136445759534) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 1130538762775740532) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513899808129212) (lf 1044931881579905060) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3424565) (lf 936856486444400708) (lf 1335443)) (node (lf 131403519221927) (lf 13422362640) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 117654187327566) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1153035863212032012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3309929) (lf 1071964470836396100) (lf 13624270987)) (node (lf 135802102669463) (lf 11543511084) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014896) (lf 891790797451083790) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429642887) (lf 12080144436) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 14362001486) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 1130538758749208632) (lf 8523620447) (lf 8523620447)) (node (lf 136905775308983) (lf 7231871356900223533078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637815463) (lf 6442999872) (lf 15637815463) (lf 15637815463)) (node (lf 48933703852101) (lf 98962489589812) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 7674584199774221926408) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099733975230) (lf 8560181053094384680996) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1062963873080770640) (lf 10000375941)) (node (lf 16174686381) (lf 1144013269854748688) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 1130493675550572552) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 7305586271203111387150) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43431850270731) (lf 3277173) (lf 9076861042636729712710) (lf 43431850270731)) (node (lf 12416639157) (lf 139649654702126) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 1130534358420930582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415221) (lf 1153052356020912142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221195) (lf 1335392) (lf 221195) (lf 221195)) (node (lf 1630403) (lf 139652339056726) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 138001997561926) (lf 942183) (lf 942183)) (node (lf 141303956300009) (lf 1062946279149895702) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1044931881714614408) (lf 1080976071694614604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035269) (lf 9372026953419035902006) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1153029265873731592) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 9076861023945032040484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 140753461706862) (lf 4764917767)) (node (lf 64325255864341) (lf 1144024264971190288) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 1153011674090078222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 9076870070726705397868) (lf 82814444134824463330082835)) (node (lf 1007679) (lf 117659958689846) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 140754334023716) (lf 778315) (lf 778315)) (node (lf 136905641205973) (lf 96766956077076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773132750418740527108) (lf 107213927219244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167502018) (lf 1116992774689177644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 138004279394392) (lf 1925283) (lf 1925283)) (node (lf 1007731) (lf 1153035863883120662) (lf 1007731) (lf 1007731))) (node (node (lf 11068532865973856059428) (lf 963886874261880899) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 1135023662652096576) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016101) (lf 1071931485487562760) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 8560172046994641551398) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1044926379995103270) (lf 1106053)) (node (lf 1433647) (lf 16643784771) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 963882476215320652) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930162339885) (lf 1153012773467504652) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1122439) (lf 3408225) (lf 8560181070686570725444) (lf 1122439)) (node (lf 1499191) (lf 138555109113872) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130531059349127182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363505) (lf 7305739393590442262542) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295670933) (lf 10939531280) (lf 14295670933) (lf 14295670933)) (node (lf 1548469) (lf 16644636744) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 138004682637422) (lf 6241820749) (lf 6241820749)) (node (lf 13798732086116386390070) (lf 1153055654958497812) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15503581351) (lf 100066497658934) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 7379517383576880857140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1152998479547695112) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902398014) (lf 7305739405685070168100) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3211577) (lf 1071964475265761348) (lf 872488965)) (node (lf 96218744414351) (lf 14362001424) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 1080981565830070358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1153055654421626892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652990688889487364) (lf 3162479) (lf 1153049061109858372) (lf 9887652990688889487364)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130538756333289492) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 9076689875064563744782) (lf 1990771) (lf 1990771))) (node (node (lf 1237141) (lf 548928) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702584) (lf 16912449614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 936856482887630916) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 8560036930209727168534) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416589989) (lf 954873085252239432) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 1135006070466150452) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 828759097586679816) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002353) (lf 1153030367264423972) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 140751448440912) (lf 13221666949)) (node (lf 12282405043) (lf 5235015696) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 1130511267736879112) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438094895) (lf 8781325797102559870990) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95667109314694) (lf 3211639) (lf 1098992666073038928) (lf 95667109314694)) (node (lf 16711622839) (lf 12080234548) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 1130494776941264932) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781667380) (lf 792716007721582612) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1810573) (lf 16107044931) (lf 1810573) (lf 1810573)) (node (lf 46734412161093) (lf 17046683744) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283577) (lf 140749300744214) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1400875) (lf 116561319460942) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 109957605818432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059760200) (lf 8707754990291166740488) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 936845490657034278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 7674728341350577111096) (lf 13355786375)) (node (lf 134702591025331) (lf 1080976068271767568) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1130504670935449612) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 7674593210272011567118) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 1548459) (lf 138550679928886) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1130512369261789222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 1098975076034707476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12148121765) (lf 107214061436974) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 918828888426643500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 138005219033176) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 6789149506826970382372) (lf 2056427) (lf 2056427))) (node (node (lf 97318390292621) (lf 1080980471888609364) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 918844280381472840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 1153049057083326472) (lf 16175145161) (lf 16175145161)) (node (lf 3522835) (lf 1153029267886997542) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 882806693846089784) (lf 1597573)) (node (lf 11142328850567594852390) (lf 139651063988320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 954875277631717452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 140749300662284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490004101) (lf 3539297) (lf 9076689904751377694788) (lf 13490004101)) (node (lf 65424767508519) (lf 98967589650476) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1130493676355878932) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 8781478919489890746382) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 131948912074768) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 116561923440716) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 1130511270958104632) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672243) (lf 7231862349700968775702) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 136352529563702) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 98962489475124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 666607517547266056) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953151) (lf 1153022670682914852) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 108863463030854) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 16912449552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 1135039055815114848) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167084) (lf 7231790287708884205582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 3375473) (lf 8560226107782356140102) (lf 11610988683)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 138000521674774) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 8781587005880947834894) (lf 16577896691) (lf 16577896691))) (node (node (lf 1515671) (lf 13690830915) (lf 1515671) (lf 1515671)) (node (lf 175926223028280) (lf 131955623329876) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 138001863344196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363702) (lf 9076545764274534137878) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637880997) (lf 1135017068199903304) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 9298059833138968330294) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 7305739390291907379208) (lf 15638257831) (lf 15638257831)) (node (lf 1157564759124410608) (lf 8781587017975575740452) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 134152230699096) (lf 1006706695)) (node (lf 16308953267) (lf 138546787123216) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 74775045799944) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 792723703900438542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898509) (lf 3449251) (lf 9076861048134287851600) (lf 44531361898509)) (node (lf 16711622837) (lf 16644472884) (lf 16711622837) (lf 16711622837)) (node (lf 12691792317210438565960) (lf 1130512369127571492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641320661) (lf 7305649324896429572116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 16913465468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1130531063778312272) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360888) (lf 7674737329858134196246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11611234443) (lf 6443089987) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 954875276826345536) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 936823495189987336) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 1107982276497424422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 891813887195267128) (lf 11208417415)) (node (lf 101716973625493) (lf 116553870327824) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130537656284774412) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 8781397854696597929998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 117660831105059) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056383) (lf 639040) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513076) (lf 7305793440084505690132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369412773) (lf 954862082686738484) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848834) (lf 1080958476085887020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 1130537662458789992) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 747687704002871332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318390243469) (lf 1144030866671910996) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 109957605867592) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 6051171644292049518604) (lf 7449976939) (lf 7449976939)) (node (lf 3293461) (lf 8707755006783841157158) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 936839987864404006) (lf 548869)) (node (lf 130303739076749) (lf 136353803845699) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 9371909869724328706120) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 6789140486433576091660) (lf 16040943787) (lf 16040943787))) (node (node (lf 40133315338247) (lf 3359067) (lf 1153049060304551992) (lf 40133315338247)) (node (lf 134702322458773) (lf 116554675683344) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 1130493675953225742) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 891809492772634638) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925139) (lf 100066497314832) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 2031680) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 138001058758712) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 891794095985967124) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 100066497396790) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 8855256906177794457646) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 140754334613612) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131228) (lf 891809494249029668) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1107986675215024184) (lf 1204363)) (node (lf 131403519221931) (lf 12080021520) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 1144050658485190732) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 1153030365653811212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3178857) (lf 9002947964452679057476) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 11543363628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314353) (lf 8781532962685419290638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282159251) (lf 11678277678) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 138552156323916) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130533261190987832) (lf 1826911) (lf 1826911)) (node (lf 140204444672183) (lf 8707601875600417259542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15637733541) (lf 116559171977280) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 9298059832039456702516) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1153003977105915912) (lf 7047274567) (lf 7047274567)) (node (lf 140203773386943) (lf 1153029267752779812) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 140750777352262) (lf 4630814725)) (node (lf 11879702701) (lf 98960341893136) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412305) (lf 1130481580922486792) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3424627) (lf 1107994367903858758) (lf 918828891447050372)) (node (lf 171527639580724) (lf 131953073193006) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804116066455) (lf 137998776336406) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 9076861011850404134926) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515657) (lf 14227767363) (lf 1515657) (lf 1515657)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1130538759554515012) (lf 942181) (lf 942181)) (node (lf 141303956300021) (lf 936845489583292438) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637880969) (lf 963882483530252364) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 1117010367546572854) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 1107975676206186532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1108015262517346412) (lf 2617368583)) (node (lf 64324987412517) (lf 1080973869248479248) (lf 64324987412517) (lf 64324987412517)) (node (lf 16107839692) (lf 1130537656016338952) (lf 16107839692) (lf 16107839692)) (node (lf 140203773452463) (lf 738668410120208398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080250834952) (lf 3416479) (lf 140753863868504) (lf 1225023080250834952)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1130534359360454692) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 8560036929110215540756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 7896017206044386557996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1130537660848177232) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 9076689879462610255894) (lf 2056315) (lf 2056315))) (node (node (lf 59926403964965) (lf 16644333646) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 117653516173376) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803301) (lf 1153035862943596552) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 9002947947960004640806) (lf 548871)) (node (lf 8707655931444491223180) (lf 131952334995552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 1135043458961997896) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930637) (lf 738667310608580620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188989884648439812) (lf 3539291) (lf 1153055657374416952) (lf 1188989884648439812)) (node (lf 9002839869819446395028) (lf 131948912312336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130511268139532302) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1107982274886811662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1745045) (lf 112155286855696) (lf 1745045) (lf 1745045)) (node (lf 8389107765) (lf 13422411848) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 16845766744) (lf 6510321749) (lf 6510321749)) (node (lf 69826975162423) (lf 1153035863748902932) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10847144912192639614982) (lf 954863182198366262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 918829987938271278) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 140754334679156) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 1062946280089419812) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3359031) (lf 107763951403076) (lf 1597587)) (node (lf 105015240155279) (lf 13690830864) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 131948912312398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 140746884317196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 909820592747806859) (lf 3342697) (lf 1098986069003272260) (lf 909820592747806859)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1130533258775068692) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 8560181040999756775438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 786510) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 140754334187576) (lf 6376054863) (lf 6376054863)) (node (lf 140204310421719) (lf 7305658333195195957270) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416508041) (lf 918844280247222307) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 1117009267900710964) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099197104318) (lf 8707755005684329529380) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1071971072335528016) (lf 11074117765)) (node (lf 131953275027628) (lf 900819985864507408) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388905489) (lf 1130494775062216712) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856700463) (lf 7674521152677973508110) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 3309941) (lf 1153052359779008582) (lf 43433863553039)) (node (lf 12416639157) (lf 100067638165556) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1130537656955863062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329300533) (lf 1153056754067488782) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220749) (lf 786499) (lf 1220749) (lf 1220749)) (node (lf 1663171) (lf 16107044960) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 1130531063107223622) (lf 843843) (lf 843843)) (node (lf 141303956299961) (lf 1071953478404653078) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1044936279761125512) (lf 1080976068271767619) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455598217) (lf 1135043457754038326) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 7674737322161552801800) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 828759099599945766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 140753864360052) (lf 4765048839)) (node (lf 64324987297813) (lf 112155421147152) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374702) (lf 792724803412082702) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 3539325) (lf 9076897092324469669996) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 12214599734) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 138000521805862) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 1044931880506163220) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348927599370608674) (lf 819750800632234030) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7822338331541218279556) (lf 94564442964012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 138004547862616) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 140747555405846) (lf 2072827) (lf 2072827))) (node (node (lf 11068532857727317475340) (lf 963886881576763476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 117654187327552) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 1098953083654438920) (lf 15638241481) (lf 15638241481)) (node (lf 3490065) (lf 8707745999584586399782) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 140748629147686) (lf 1138821)) (node (lf 61026049810471) (lf 16644595808) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 112156629123148) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 828759097855115276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004103) (lf 3473761) (lf 8707755023276515573828) (lf 13490004103)) (node (lf 31339772796967) (lf 139654620758032) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1130538755930636302) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 7674674275065304383502) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 6442999824) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 138005085290612) (lf 8389369941) (lf 8389369941)) (node (lf 13798732086116386258998) (lf 6125057705276382412822) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12282290311) (lf 107214598307894) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 792711608869699592) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 7674674287159932289060) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1107993272284790852) (lf 1409359877)) (node (lf 105015105872015) (lf 786448) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 136353803927638) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 6051198666989325418510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797105876965343236) (lf 3211631) (lf 9076861041537218084932) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 98967723868206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 140754333892628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 1153030365788028942) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659209) (lf 13422362691) (lf 10134659209) (lf 10134659209)) (node (lf 1441187619047702584) (lf 17046683726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17047478486) (lf 1130517868833275972) (lf 17047478486) (lf 17047478486)) (node (lf 140204310192311) (lf 8707610882799672016918) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11879620745) (lf 963880284506996808) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 936845488643768328) (lf 16040927463) (lf 16040927463)) (node (lf 141304358969585) (lf 936838888352776228) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 127555160834136) (lf 13221798021)) (node (lf 12148170899) (lf 116553870213136) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130512367248523272) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 9076473702282449567758) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11678113930) (lf 3252619) (lf 1107999865461997648) (lf 11678113930)) (node (lf 16711622839) (lf 117659824472116) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 138000521789476) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724904574675183108148) (lf 6125057704176870785044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1810621) (lf 2031779) (lf 1810621) (lf 1810621)) (node (lf 97926090784102505085681668) (lf 16644964464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 1153022669743390742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154485291) (lf 117653516173379) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 136352864206912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621357445551800392) (lf 9002902895471056437256) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3350935) (lf 96768164036646) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 882806687940509752) (lf 10134610055)) (node (lf 99517816152213) (lf 136353132675088) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 747675609374965774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 945853788350218387) (lf 3473791) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056381) (lf 139650191573046) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1130517866820010022) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 1107982275289464852) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11611185285) (lf 819754099167117364) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1080958476085739564) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 17181925464) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 7231871364596804927524) (lf 2072701) (lf 2072701))) (node (node (lf 130303739125925) (lf 136353669611587) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 7896125307828606435400) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016073) (lf 9076861008551869251592) (lf 16712016073) (lf 16712016073)) (node (lf 3178773) (lf 7674737338654227218470) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 891813893100847160) (lf 1138823)) (node (lf 11142328850567594852366) (lf 1144046255204073539) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1117009269511323724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 7674674273965792755724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1646729) (lf 3162467) (lf 1153030369411907652) (lf 1646729)) (node (lf 65424767508503) (lf 100067101294636) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 1130494775867523092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347153) (lf 1153022669206519822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47832446984199) (lf 16643547152) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1130512370469748792) (lf 1810645) (lf 1810645)) (node (lf 136905775538391) (lf 7305649325995941199894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1153002877594271752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358887647) (lf 7305793448880598712356) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1044943977013116998) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 17046683664) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1144046255204073568) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 7305577264003856629774) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 3408241) (lf 8781587036667273412678) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1130504671606538262) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 9076734911060837531662) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416376969) (lf 1335374) (lf 12416376969) (lf 12416376969)) (node (lf 175926223011896) (lf 16644735060) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968232630) (lf 1153012774138593302) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637717129) (lf 1144024264971190339) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745161) (lf 9371846809433940754486) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 7674674271766769500168) (lf 16577847527) (lf 16577847527)) (node (lf 141304291885304) (lf 9002947946860493013028) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 135251742343256) (lf 1543577607)) (node (lf 16308920467) (lf 918844280247222288) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 137997836812296) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 6789140487533087719438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 3187075) (lf 1153051260938453072) (lf 44531361898505)) (node (lf 2039993) (lf 138550545711156) (lf 2039993) (lf 2039993)) (node (lf 1549287205854937160) (lf 1130517866685792292) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905641320629) (lf 7674584206371291693076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 17047683198) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1062963868517138459) (lf 1876131) (lf 1876131)) (node (lf 1153058410315284664) (lf 891795195497594902) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15772000427) (lf 13087014990) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 112156629106752) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 8560226073697495678984) (lf 16175145191) (lf 16175145191)) (node (lf 3178761) (lf 140749300875302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 1153030368606601272) (lf 13355901063)) (node (lf 134702591025317) (lf 6443089936) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 1130538755796418572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 9076545759876487626766) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981059645083369476) (lf 131952334995523) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 14227767360) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 7674728321559367811092) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99517413499013) (lf 107214464090164) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 136350985355308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 1130538761970434152) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 8560036937906308562980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130304007577765) (lf 117654187327555) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1080973869248528456) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 792711609138135052) (lf 7315742795) (lf 7315742795)) (node (lf 3162391) (lf 8781541983078813581350) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8560226090190170095654) (lf 90119)) (node (lf 130304812884109) (lf 136353804738646) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 1080973869248675912) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7231862344203410636812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1188959098322862084) (lf 3391835) (lf 9076861034940148318264) (lf 1188959098322862084)) (node (lf 6936804533563976614036) (lf 136353669611536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1130494775464869902) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 936845489046421518) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408787) (lf 4496818192) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 16912449600) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 138001864065092) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1153030366190682132) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10846928735012479320070) (lf 900819991971561526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520135) (lf 1116992774823395374) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131196) (lf 936845490522816548) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3522863) (lf 140749837828152) (lf 1335435)) (node (lf 105015240155303) (lf 12214255632) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806735) (lf 9372081008709192351820) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 936825694213242892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624254603) (lf 3211625) (lf 1153035866970128452) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 116559775957036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653250196) (lf 1130517865612050452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132506789224625) (lf 9076680867865308987406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 11677491246) (lf 14429642899) (lf 14429642899)) (node (lf 8523341879) (lf 139651667968076) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440087) (lf 9076536757075279380502) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416589991) (lf 116561319460928) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 9371846808334429126708) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 7231862342004387381256) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106334) (lf 7674737337554715590692) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 114361021169744) (lf 11074084997)) (node (lf 132503030849709) (lf 136351521865744) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434513) (lf 1130484879457419272) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856929871) (lf 792716007318929422) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171471) (lf 3195253) (lf 140750776631366) (lf 1171471)) (node (lf 171528109367350) (lf 16644423726) (lf 171528109367350) (lf 171528109367350)) (node (lf 1108007568553951430) (lf 1130531059885998102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 1153051256509267982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165137297544) (lf 14362001475) (lf 101165137297544) (lf 101165137297544)) (node (lf 680003) (lf 16644751446) (lf 680003) (lf 680003)) (node (lf 827459) (lf 140754334285892) (lf 827459) (lf 827459)) (node (lf 136905775554793) (lf 96767090294806) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828759099600830600) (lf 112156629106755) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107132035271) (lf 9371909859828724056118) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 882780299661443080) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 140748494929956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 140753327489132) (lf 4764852231)) (node (lf 31339638464533) (lf 136352864206864) (lf 31339638464533) (lf 31339638464533)) (node (lf 16107839688) (lf 1130538755527983112) (lf 16107839688) (lf 16107839688)) (node (lf 1144046262788374758) (lf 8560027918612425900046) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1204243) (lf 3441021) (lf 140753998102616) (lf 1204243)) (node (lf 516139) (lf 12214452278) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 1130537657895387172) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 891809493175287828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 819749701120606252) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 810742497369554988) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 140751447654427) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 1153030366324899862) (lf 1024123) (lf 1024123))) (node (node (lf 59926403915789) (lf 16643637315) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 116554675683392) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1044909887320686600) (lf 16175145189) (lf 16175145189)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 9076734924254977064998) (lf 155659)) (node (lf 8707709976289488486540) (lf 131948912312387) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1144050658216755272) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 9076536751577721241612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1188989885118226438) (lf 3318163) (lf 7674737355146901635140) (lf 1188989885118226438)) (node (lf 9002857884217955877012) (lf 139646433230864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 140749300678670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925125) (lf 5235040272) (lf 12147925125) (lf 12147925125)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 138004279984232) (lf 6510321741) (lf 6510321741)) (node (lf 69826975031351) (lf 140747421188116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282355879) (lf 954870335600754742) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 954858784957300782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 140754334695542) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 140749300858916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 1044942877501489220) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 638992) (lf 131404458762415) (lf 131404458762415)) (node (lf 100948774286038799349235726) (lf 136355548889166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 9076861010750892507148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 3195245) (lf 1107993268392230980) (lf 1155085)) (node (lf 135801968418967) (lf 16644407340) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 1130534358286712852) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445818464106941382832) (lf 8707754993589701623822) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 16107044942) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1130512371275055172) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421687) (lf 7674593214670058078230) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880999) (lf 109956397858883) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 963869282746941492) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 7305658325498614562824) (lf 7986798663) (lf 7986798663)) (node (lf 9408965512754617893054) (lf 8781541981979301953572) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1098992670099800144) (lf 13221601413)) (node (lf 3691421747) (lf 109955995140112) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 138000521560072) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 8559964868217642598414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95667109314694) (lf 3342709) (lf 1153055658313941062) (lf 95667109314694)) (node (lf 136901614297269) (lf 12080119860) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553853078) (lf 1130538756467507222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329169461) (lf 6051207677487115059220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1548437) (lf 1597536) (lf 1548437) (lf 1548437)) (node (lf 1728707) (lf 2031712) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 1130533262130511942) (lf 843811) (lf 843811)) (node (lf 136905775456441) (lf 1098975076168925206) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1044936280432230536) (lf 1144026463994478659) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595131529) (lf 1144050657008795702) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800420) (lf 891787498916200456) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3285391) (lf 882802295128490022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 140753998577782) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 954875276826345488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 1130494775330652172) (lf 7718232147) (lf 7718232147)) (node (lf 1144046262788341934) (lf 7231871352502177021966) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 3359103) (lf 1153056760375722092) (lf 12013707411)) (node (lf 1564861) (lf 131953610063926) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1130504672680280102) (lf 778267) (lf 778267)) (node (lf 136905641074869) (lf 1062946279015677972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348923200854310916) (lf 900815587817930787) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 900814489917128748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 138004682096728) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 9076861016248450646038) (lf 2089211) (lf 2089211))) (node (node (lf 11068532865973856059404) (lf 116554675683395) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 131948912312384) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 1107960283043397640) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522833) (lf 8781532975879558823974) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 9076861025044543668262) (lf 1204357)) (node (lf 61027123585063) (lf 138551552344160) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132676) (lf 1080976068271784012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 936845488912203788) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490004103) (lf 3490145) (lf 8781541999571487998020) (lf 13490004103)) (node (lf 34638441930791) (lf 1144052852273938448) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 140754333843470) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 828740402667782158) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408773) (lf 13087014928) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 139651399532616) (lf 1548461) (lf 1548461)) (node (lf 8389369933) (lf 138005219508342) (lf 8389369933) (lf 8389369933)) (node (lf 13798700558169410289718) (lf 792723704437309462) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15503646887) (lf 1080963977066709046) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 1116992775226048564) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 7674485120582419595272) (lf 16443547845) (lf 16443547845)) (node (lf 115457101795695841518534718) (lf 828752497295687716) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3309881) (lf 140750643134532) (lf 2483101701)) (node (lf 131403384938639) (lf 16107044880) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1144031961552781398) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 6124985643284297842702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 1153055658179723332) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 1130493676490096662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679251) (lf 936826793724870670) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376981) (lf 13423370312) (lf 12416376981) (lf 12416376981)) (node (lf 1441187619047702584) (lf 117661971955796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 107758045659163) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 8781397859094644441110) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637815461) (lf 1080973872671359048) (lf 15637815461) (lf 15637815461)) (node (lf 57730333810761) (lf 900819987475267638) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 96766150770696) (lf 16577798375) (lf 16577798375)) (node (lf 141304224751857) (lf 8560226089090658467876) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 129754184122456) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 6442975248) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 1130517864806744072) (lf 53331750363153) (lf 53331750363153)) (node (lf 110620845065368920025317422) (lf 1153003977508569102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11678113926) (lf 3277175) (lf 140751447720016) (lf 11678113926)) (node (lf 1515701) (lf 12080382004) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 1130504672546062372) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101521842143284) (lf 792723704303091732) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 120958896734348) (lf 2031683) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 140754334302278) (lf 1925349) (lf 1925349)) (node (lf 141303956185273) (lf 7305793441184017317910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7181017131) (lf 117660831105102) (lf 7181017131) (lf 7181017131)) (node (lf 1044949476249747592) (lf 1135017065582231616) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621357445551784008) (lf 9076689871766028861448) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3482023) (lf 1044931881714122790) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 1153029269094957112) (lf 11208351879)) (node (lf 134702322573477) (lf 1135019264605519888) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 8560036925811680657422) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 13422362688) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 137999850078246) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 140749300727828) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15369347237) (lf 900818886352863267) (lf 15369347237) (lf 15369347237)) (node (lf 47834058006599) (lf 954857685445673004) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347548) (lf 7305658340891777351716) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 130303739125901) (lf 136353670520916) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 8855355999663247949896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 1153051256106614792) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195157) (lf 891803991590617126) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 936849889374634040) (lf 1204359)) (node (lf 11142328850567594819598) (lf 139654621323390) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 9298113888429124780108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 828739303156154380) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3195235) (lf 936856480538820676) (lf 1138699)) (node (lf 65424633159703) (lf 11543248940) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 138000521658388) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347121) (lf 7305793436785970806798) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252047976952643590) (lf 139646432993296) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362592311) (lf 13690994764) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1130517868027969592) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538359) (lf 7674584207470803320854) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11879637157) (lf 1144014371850010678) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 900818887963639860) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 141304358887615) (lf 7674728330355460833316) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 1062958375522631750) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 94564442800144) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 137997836312584) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 7674512145478718750734) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988677) (lf 3457393) (lf 1153035867104346182) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130511268676403222) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662515) (lf 1153035863346249742) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220745) (lf 639043) (lf 1220745) (lf 1220745)) (node (lf 1597507) (lf 138552693194836) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1130533261996294212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 828759098526203926) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416589961) (lf 1144024269602144328) (lf 12416589961) (lf 12416589961)) (node (lf 99135754527527676485877828) (lf 1080963973643878454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 828737104132898824) (lf 16040911047) (lf 16040911047)) (node (lf 141304291885296) (lf 9076734923155465437220) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 17181311064) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 109956397858832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 1130531058946473992) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192058031) (lf 7231862345302922264590) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361882121) (lf 3219847) (lf 1153055658985029712) (lf 44531361882121)) (node (lf 516157) (lf 139650057355316) (lf 516157) (lf 516157)) (node (lf 1549291054346977352) (lf 137999715860516) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664576213) (lf 792724803814735892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1130533262801600592) (lf 1925351) (lf 1925351)) (node (lf 1121531563521933496) (lf 8560181045397803286550) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745452171) (lf 131952334995534) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 136353132675136) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 8707800026287440527368) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 7305739406784581795878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 8707800052675719594040) (lf 13356032135)) (node (lf 134702591025301) (lf 131948912164880) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 140754333827084) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 1153012773601722382) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220755) (lf 139651063988259) (lf 1220755) (lf 1220755)) (node (lf 2056371) (lf 14362001472) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 882786896731209748) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229502117) (lf 1080971125033140276) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 9076545771971115532324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103915728511117) (lf 117660831187030) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 7896161336625625464904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 6051207673089068548108) (lf 16040960235) (lf 16040960235)) (node (lf 3277079) (lf 9002902911963730853926) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p34291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168474c4007800e037c042805d00be018402d814f0f9a04cc47a91331d5208a47fa513380b2003400088510b3e171c2dc8ee3200a401c24390698af23a662e9912b06b123d61a880df010a017c0418059001200041ec83d30b720d2c1c984a903563b8c802848701f7137443e88df0fee03ea0a7c35100ba017c030808300b2003400090391e8a3f4c1a581330b8e3ba482388510726121c1ec84a9034a3e1c2c39068800f053c00388f49c8308ac89991771d3244f47205133a2d2452476448f5849211920a7c00708c2016402d80070526021402e805f00c223d47a18f291c8e0f1c0b0823501a208dc1198f471e9200947a685a1029d446e4548ef3917221fa0a7c5791976003400084650ce6174445387cb109e0d6424384851da63d3c0a7810b06063a3635f825e9d1702ac06848f582660a4c042805f00c2016c02c88f51cda3f4476f8fd501a20f1c24380251fae04c4254911a91eb001c232867302660d441498085015e016c0418059032617cc1ea834b072612a426288f507de02c47468e891c723a2c243911a9d1b0d4404180590be60f540c9834b072612ec26284c1024e12a409d81d102c204cc11a80d1046600540558ee509f6055428e8e8d0606445c88e825f0d3a1afc3b090611de64084775905b091a09ac5d64ef3a236121c2428ef2a23715e4006800120d344cc1ac4ee58a120bd40ab4e8d89f6055428e8303154e3b947759057091a1654746905a9dcb121c2428eef1de61644746c277030523d677288f5046e3a32772ceed20aa121c89a48f5801a00042bc8357109e1f2c45385d10b42168c83447f986960e323e6ce4d04523cba003c0df015e001c0f18351010a017c030805b00b214843e688f508320f840688ea91ce6171c3fc885091eb45ec1f38293010a017402f806100b61fe447a8f2d1c8a0f1c1188f3322923cda47ac52107ce0d44042805f00c2020c099813b02ae0bd418988f51dc20f547ef913d22f123d6041805906960f1c0e6815f11ea0e4c0988555002e060a47ac52107ce021402f805b00b2130426284bb0a120f840688e7722d239f23fcc3e706a2021402e805b010601640b0822b045206ac0cf81930ff2393c8a48e528ff31484099815700ae0f5417a834b0726049c26084bb223600ba3e6c52107ce017402f806100b223d43fc84670fd204cc0ab82ef05e63b94428865f0f993b96006800900023b9c89f903a90a30d2c1c747f987ce017402f806100b61fe47a18f291c8e0f1c11b8f4922923d323fcc521026604ec0ab82f507ce0d4402f806100b6020c8b6819322e614841f3805906960f1c1c984c1098a12ec28483e101a245ba3f4cf430696458a3e6c5c70475001e1f380df010a02bc00680070002148405c914d0fd21f3442883570af2161c772831702ae04cc122805d00be018402c88f51e863ca43fc916186964582772c3e700ba017c030805b00b23b9447a8aa10ff301743fc9175078e04cc7a44ee58a420d44772841907c203448bb8e729dcb45ec772813322ee45e4799517b8492119a772d1771dca45e61e39013836e3dda772d013090e3b928bbc229033e06ac73351758ff20f1c776848720a945ce80e83d51dce06947c2913d84ce44f28b8c02502611fe61a8805d00be0184041800b001200047a18fd102663b9c1ea903b090e03ec0d287f91f0a1f3c2c3880902dd1dde3b3877691eb003400480011e8a04cc774913f208d21be47a886ea2df3a34745516da2da3f4a746d1691d1945b60e783c71fa145ae2ff8666a2d3168c8965167862e08240ab817700aa148428e8372a2cb08a472451639e863ca48b0c5c7071d457e0ec8245047d457628e810d02ad04460818111005d456e0ec823ea29b00340038001017245341aa51598a32127a8abc34b072545568a0853ca2a70d2c2e38392a2a305842e3819ca29f213c46f8832a29b21448a5c8d50fd145262d0912c90db23c4436514791721fe2458c8d5116144c689887f6a28b1db43c5514391be213a43cc8f110f120664728818a283238c449513f890e0d5442987cf0ff203ea89ec00d001600042c3835702e244ee42a888f101544e63048680a26f17d41ec5135801a00041aa913389ba213c898c8df10f944be2fa87608f531dbc3d4512d801a00042bc83570ba644ae42788df114d44a62ff863a917f22fc33f482b9056236c473512783b208ea892c5610ace199a477c5bd0e7522fe47788f111751f5e3eb88bea2471da429886490f21448617e8242a23f058c0b28302a23b076410750f58ed2192487a511b87c2142288cc76d063218dc3c642a5863e0a923f6d10b06691f663ec87eca22f05cc1888208a22b2104414c8e51051444e1a6834f0a11444630781eea21f094c886c1d906220c0a885c8e310810a9612782a4a213165c1b85107900623e646e880e8cdf02bc070466d8cda157c33740d581aa007406b484991f20cd43edc7db1091209e3ed8826a20b1f1c44e8552904b20943ca48f5918223d2881c21d104b23d44608824a2030cbc3dd482191e2208287fc471094143f633f877d117a238e47288e2a1f723c447750f98622082a87bc8a511ba227287ac3230a621e54879c33921e323bc478883e985f14a4598433d88860cee294853c85bf0cf416f833a8a8343c46118437185d14fe2a084e30a7d43c6221844f1831) (ReplayFast.packedGroup 6 0x12a402c9135010a04cc353820d20b203ec77846a79dda03ec82a420d8b42083489683e707de119482b869d20bd0836106916907ce0fbc07d84651dde1a7477b420d844e3bd2003c29301be021402e805f00c2016c02c800b0002001c10686a71eb6392c7ab8f431e5a08a40b0819d0aaa157c2cf85bb033e3d7c78e857b0ba6229c3e5880502de078c0f38e931ec11a9e149805d00be016c02c86a71e8a3cbc3e691508d4f0a4c02e805f00b601642058f2b1e5239141e088510b7e170c79b8f3b1d463cd406b805f00ba016489a8f33010a084c44e440b80ba016c02c85c722a2458c8b28f40841b0a4c06f808500be018402d80590816083475490391fea08a40b0819d0b8216ec0cf81a7026642f485d8fa720f23fb4781420d8816017c030805b041a39c406a805f00c2102c1068fd1000e3f9402f806100b639c41188ffd04260a4c042805901a200940988881098640047f58ffb113a3fe4353900d8796119a7f5c4070d421192440c29300b2017c030805b1ce2034401281310276005474582311ffa08b4109834919e602144408ff9201a12f42389001113a3fac7fd500d91020d242638509080a119435487ad0a3a0dcc2aa85590b2e1d8c39d4e9f80be018402d8e71044608b41228e9e91030d241e5858d11020dc47f8c4710a113a7e02f806119e6021404181cd0b36060c1308ea509123ffc13b828306050836205800705260214030805b00b2002c0008161041a06742aa855f0b3e16ec06a8e9f1d0a3ab40cf8e610af6174c45387cb100a05bc0f181e71d5e3a4e20386a10c790836205806100b60834742805b00c208ac7588e3d80c2016c099813b1c7a3a4c042806100b606ac0cf8ead1cc23fb61338fec841b08a411b823304260832466c0fd119a20ca7f7c4070c0d3fb600580010b4215ec8b7420d80c2102c09d901d02663b9c003902906924104684816105260214057805901a23a2c00a802502623fb41e5858d0b7622041b78371080e11c425081a5207e181c7c2820d0ae2099c0f386e316c53fb62548061207604ec1a48d09010640f42d08fed1f9e130c821889d207e164c203846506e619cc23f85d5223613727e7cfcf0a113fb61a484bd08e2410c44e903f1fd7164c20383729f9f12a41a4840508ca19cc2ea81d11152166c3e7837310fe11fc26e440b800e0a4c06f805f00b6016420591511f9e03547394fcf8526454406a8e6f190e3ba61e0834b10a20e342aa855f098212ec440850907f60f9400a836e91031014230440b9102084c00380df010a017c02d81330276102c7f38fd31ce63b8c7f090050462402c67a834b052601640688e8b002a009409884a90982131425d900f0a12125c73c9009113a39f68038e7b878644ca73cc59308220dca24bc47f092e3a94135900c8817084c042805f00b60164736840b1cde0f04042805f00b6016489a88511cee16fc2e18e7b1cfa227473c8ea3880e1a84231440b84260d2c1498059046203447459135002a009409884c1098a12ec20583c110a215541b78407080a142467e8cf91a02227467d440b9fde33c47f58ff10a1222747f686a108161192736c34b1f9e39b467683c101a23a2c428838d002a155426084bb06de0dc428c85089d230f047514881800e037c042805b0106002c000813302763a444408e871c7e3a5411581ab033e3aec75c8e630b4245ca440c0590b8e08a48158ee9208e22048248ea787862142752c009000244c2466c8df0fed22061148237209a407c2e382130b9607442cd80551a160d2c02c83931d1612a426084c509764144284889d209610441b9847f092e1374827888104d615dc35a86d50fa62332748c0590b8e001c042805b206208a40d58e9122c63a8a748c5c7010a001c818819f045208ac09d813300b638ee1a580590016000442883930782131471d8ea51d22397c75385a922e715ec133916f8ba605c48b6d14d114d40c602c85c700b640c47419163878221428a4c59b00aa0dba818c0590b8e084c1a58237226a3a2c42883930782130426284bb1a0e40cc81790350a122274818840b08ca1a7481b489d8b52003400585750cea17ec2e988a50f8e227445985530e12195242ac88f10a93aae02f805d00b2037c79791351e660d2c042848701f623d42548f3710fb16fc1c94007800e0a4c06f805d00be018402c887d1d563d6c8a88f2e9d57037c042805f00c201640998eab20723fd485c8161033a17042dd819f217a452485d4eab81be021402f805b00b2454473990051dc6033c0128131095203ea43ec0070526021402e805f00c2016443e8eab1e863cb40b0819d0b8216ec0cf8f631ebe203478e4eab8526001c43e805d00be016c02c915101aa391243ec13310fa035475540fb890e002400080faa26303f489884dca29b237c402514991ea20342438eda9d57021402f806100b601647388eab1c7a05840ce84870b8216ec75888f51d5921f602c91510696021402f805b00b20034000913501aa39d471b8e77090e15e447a83591cf6213c2df87cb072621f489fc4a909b905560aa8302a27b021402e805f11ea4524406848507de3c5479c8f3502be01442ca81fd050a060a89ac3c7226716e4428480d8b4215e400580012292174c05888ad02de1f563ea880c9d3339ec113c48711e908861138221060523d600680010af2)) (q (ReplayFast.packedGroup 6 0x1a5411188510cd60f042ff8f2b1e6a0fbc8b48f3b0f323cf2003c05f001a002402e805900b6391400380d681f71aa4233400780be0034004805d00b2016c72291351e6616847948085042608b400380fb029e3cac1e08ea310a23cd42e185fb0cea15d43c08f3b0bae1ad44528f390f8e22cc32a878f1e7a1aa4113c7530f81053e02e805f1e52021440681b31e2903ee02f805d00b244d47998f29057a170c42883c11e623cac89e8eab1da1001e006800901f6017c02e8059226a3ccc7948007010a06cc78a880d1e560f0416e8bb881f70164004805d00be003489a8f29049203ec79583c108cd03ee02e805f1e623ccc7948083227a051a006c00d0b8e0d2c004808500ba016c02c80fb029e45440d582271ca6393c34a8223072621443358735078217fc72a8e491ca20fbc8b4422781f60024006805900b601740a780d684471a54336414f845208ac72940fb801a002402e8f4d0012017402d8e4700b208dc06b400d801a03ec0cf81ab0012021402e805b001600040a78e4f1c8616842bd85d3114e1f2c402816f03c6079c12686a11ca1053e02c80d701f70034114818f001a0024042805d00b6102c0d5819f1c9e2034721400d8b8e0d2c004805d00be018402d80591c8e1fa489a839307823d242548f471e82035c004805d00b6391c0428233046a168465d8161225a003440680fb07de121478b8ed31e963d3c02882850b22060c0c78203060603bc746400981be017c030805b00b2053c0048ea920721f3c7fa4009829e017c030805b092e3f4473880091ffa07e611880d48013053c02f806100b6125c738805901ae053c02f8061092e002409d8fde8013017c030814f092e3f4441a8007010a017c030805b1ce20164068806100be04cc7708ff700123fe48098029002a017c0308e3904ce39b47f24009804e005402f8061044e3fb47f28f770b3612ec02f806100b639c4111832b19e609841298009060612240fc8ffe906b053c02f8061092e04ec7ef883500b2016c030805f029e125c06b8e70906b0b040a7805f00c2016c24b8e711fa2021402c80d1002a0094013813302623b847fb84a901f63f942548249201a3a7a24bc14f00c2016c02c8161092e3a1441a8eb1045617040d5819d1d5a0acc75985a300c2016c74281ab1d5a02140058001033e39842bd85d3114e1f2c402816f03c6079c12686a11d5d20d60a7806100b6125c71e8e84892f125c41a4e6d80120f2c2c68e3788fe0dc241ac05901aa0344012818f0261125e02c84970f9f08a406b40a9815208cc06744978952053c0038085015e0184099813b025a3b9c81d80fb20520354119823700b203447458015092e0f2c5dc85f108cd125e0309041203a3b9c041903d1fda3e142cd9041207a16841a4903b203a342425481610326125c7e784c320861f3c162826122ce060a3e7c831106a1f1c3e788d11152233638b85450ba5125e1a4847708e215c47f7837285070094068400d801a0004834414f829e037c042805f00b60a0c4668e73027604cc77184971c6d390612d83029c6f3f841a5805901aa0e4c068822d046215542b285c30b720054012900b200e04c47f682b71ef2094c25dc2450305125e802813b1fc204cc77184a901f63f9c25d84c1095233d41a5805901aa034474582230462005401385092016125c73c90090c0e39f41a58fed0f023de4359859b0ae20e0c1b848cd829e016c02f88cd1cea04cc71b8e411cd939be377875e9cdb016c02f8c870696021402c91351dd20e4c73b8e6f0b7e3a62720c14f00b6017c4668e75026638dc643808500b212a407d8ee91cdd233602c80d1004e005414180d5045a44d409d814f0696020c0e68249048a21f4466812d072615542e1818311eb094c15b48cd80b203440128e8b026602bc09884c109763b9243ec52108c90a0e099814f0696037c042805f00b601647e98edf1faa39b424391351fae23d407d8fd9095221f2106c309067107e62cb805503f20a0c0c1414f829e171c1064881a29a20ca3c0c5a1001a002c2fd86750aea05562a990f70ba9053e0a7815501be021402d805922a208a411581ab033e069c74a8ebb1d72398c0998fed1c7d053e2e3820d02aa037c0a7902b00b63a1c2e38085010601648a88237046a3a9c09d81d100aa411c09d9049209a1684685834b07263a2c25484c1098a12ec28487810ce61ab42ea8e79115211fc43fc7cf10fe13723c0cd0b0a121ebc82987c10f7e1e043af40098012000446682c4829f055406f8085029d05560aa88809c77078c12648818b8e01648a8820d86960164096839282ab05542e381a7033e06ac1158881041a021402d813300b2214471d8e909103171c1a5805911020e4a71cc587001a0004243826706b2453c1624881898a05541068059226a220409691509103021402d8880913b0c1c87a47af8ede1eba440c249034e04cc72083e708c9083611480d482ab016c02c8155191208347748e82841b016c0aa85c7010a0d2c02c83931d1212a409980fb1c7105562e381610696001c042805901aa3a2c4288393046e08cc11a83c10952130426284bb041a40d48198d070a1204b489a902f0b52341c06880250276406c29084650ce6175445288a90f8e1f3c46888350e2e0b14359826104be0552353c8b91069083602c85c706960e4c06a8237098a) (q (ReplayFast.packedGroup 6 0x1f7c46f884f230e44cc1e18f9f068200e41ac848722de3b747df829f231704dc78f518983823e1a8b7c34122dd461e02f815d0fbe1f8c46f888f109e20540c6854d0b623efc89983c31f3e45be01c83592062121c3a08fbd04fe3b721abc05f1f6a16e41a5808f0fbe1f8c46f888f109e20541ab918705320a6c78f8fbf098a45ba8c3c15d031a46162d89183a1ee3efa1abc05f011e1f7c46f884f06ad4606149829922ea45fe2628f1ea2fb05740c681870b5a084c7dd868b0f3219b28bdc1af1f2945e63ab8fc09cfb12142448f9f1cfa3b728bbc1e1060545d62dc834b07221cfc1e186bb1f3e45a47de51739f3e1c661e1838e8e2b1c642a58714a2df1d1c1c88fbd07863e7c8b4c03920610d5e7da8a671f3e0d0401c835906ae121c1f78edd029a382a533c3c314cd1d0601c8359206211fc7de858b0e8144b68968fb6a2cf05742d9818ca2cb23944498538a2c7057414c913d831a44f4407511b8b6e16cc0ae83430fbe1f943f1911b11be20f4447868f113e218440a8fbb22c217ec3598552a2c30d0c0ae85b3031a0e0414984a90e7d3aee75d8380a23716cc0ae83430fbe1f943f188df107a223c44f8861102a0e040c584a90426446c39f514f9f4e3ed40308fbf1d76442289ec8dd0fba023a898c85f209e062a896cfa72026403a88dc5670d6619ac2a985fb1f75403e7bc8fb500c20d0c2d9808f0fca20f4430838102ba1f8c44788150316063414984a922123efc758821301aa398c2158fbb201e410a884c3430b5e12ac1c050fd80a6051a87bc74b1f813cf60ae8f3ca17b0ef47da4ff59fea205a83cc03520d3023482cc7e5107a22b42e941ff8b4e0a647b28e9f209507ce0ff81f3060541468a1885aa09f223c40a504b8aea174a821c5bd0e86159c33850418ba640fe73888a4a06b00d40998edca0671dfc31d85670df140c61a08583203b12141ac501b87ae404e0d58f868fef1f7c46f87f7026204cc0738edd091200d413580fca01f1e647e04e839da2398a267c34b078a3a0a266c4cd09fa133a806c07f22c1402e23884caa0131aec2cb8570a00f04fc76e4fff8b960d042bc83b11c96229c45588df111e213c3f18fff026a3b740219001890e0d627ffcdab03a200e4046822900b6398a7fec34922113fee02e8121000602327fcc29f1ec93fd641e88ad0b9d3fbe01b80331c153fb61a18381023e3f865b4885c9fbf16bc25983809fb33d040308fd7915602347e9c88f0fc50af62e1807307210aee15d82f705793f4603180a10021393e0ad8e4e9f9f1be412b85589ecb05747ad4f6382ba0a6c0c68e9f0ba93d860ae818b1ebf3a8c0464f5b8b4e01a40c64f4f8d761d2439f4f4d86960e2a7a5c15d01d20a640c681211e93204c5b4c8b90ffd0a4603c838e851b0a44178828c91a7043428e84a08e07154c388889f11be234a37ec309060a0c1c5b446438e4a02122acc7030ab21bf231fc6430aae18fa7a2c7670a2e02c441a861503de3d0e474881b9182206a40fc84b103d3d062d285d29e7b203c42c818b019a3ac279dc7451f813ce62cd81829e6f12542844f358d761bea799c6bb0b2e1bea798c3490b36060c0828119005e02f41b94f2b86560ad2781c593082a190a60ac44708b6114c60a4825843a1da4412416f82b600f40f3816e9deb04641454ef1814a033a777c0a501893bb63b7876d0f791d0635d86fe8e7b1cf42b087409dd3412c826867520913b8e0b08ee18b8a0672479c8f3105f236c4174edf8e761ce415984c89da711cc36348c791be231a768c0a501a1076e0b181db005d3aee748808e9d33018474c4eb985360632759c0210ae13ac62d98eaf86860dfa756c34300da0e02755c809119722e44654ea984a60c0a753c1610b8215c2751c8f90fb9201640288df0fbd3a7e47c88a49d330d0c1bf8e9381163a4642c88dd0fb90a0e00f82829d1b0eec1d08c54996334a41338cb090eb236c43a4e858ece43f2741c04906e11b062b887710d82142273ec05306e139e618487788eef14443bb4e7786820d5a73ac34306f539c646e88589cdb056c0b747798ece1de272ac767061a1de2728c7711ca1394e1a08579075a0d5a728c6bd0a11393e133857b008205c2725c5790762174a724c2c5101e23744184e478dea1e22722c3dd0a1e0fca3f4c7e90a7538f628c835d083138e63b785330e6a1eaa106c321041922ce37886df0ae120d618786150ef9203618485110a4e1fee29e87e986720fe644b8899108d0fd61fa84e507f11f4e28684d90a6d1f363b6851b0dce1e323e5c5170c1a43f23c5c51f0f151f1e3b687890f161aec2c885708f031f7c00887cb0f91195630183e4846701f411944bb8ede1c6c3d584fd0d8d125e29e8795081743ec4484233869613142e18392829f0cbc3d7400b8b1a0daa004c57b02dd001e004805d000e018402f8f2d1e86016c725822903563d7c0a78f6301be3d6c111800b0b463d943cc8f66829f002402e800700c2017c7968f4303563d7c2d0800a810b0cb43d4400b80120174003806100be3cb47a1805b1c9608a40d58f5f01be3d6c042800b0002067c78e857b0ba6229c3e5880502de078c0f3824d0d423d82003c00901be017402f805b00b2001c7a28e4d0f9a035a006c7d30ff5001e004808500ba017c02d8059001a3ca472291351e66001c79b85bf0462) (ReplayFast.packedGroup 6 0xdc28b9d04f070145c62ab866aa29f140c27f84c69d070d0c0d88f7902ba16cc14c917b0319153609c8f1e8243010c24380e906b2048442680d791ba1ff2047cfb7011e462406b4549a2e2033a06bcf951d06035c8a785b9069615342a4854320263de402f808d0fc6223c40a8e7d031a3efc8bc874707223ef41e185831f3d3a0e06b914f0a9a3a0c7058007202602347bc87e3111e20548808e7d1e3e45d47df4e83a2e6016c74151738a9a035c8bf8f1f22ea3efc8a7808d0fc6223c40a8e7d22e545d68a785b9069615242a184c507220f0c7cf85831f7a1aec39f829305663de402f9174a2ff153406b914f00ba02343f1888f102a44048b9d0131ef144062a4854320370a640c647418692013c3a040d79f4e035c7c34f3d8426035206bc54d0a8606ac7bc901b01ad3ae6884904f1cf9035e030808d1ec21f7410988dd1e7a035c73146b389121b522a6c54d0d66440273ec15d1d71213e046803522e51ace7c3854d0bd617d42f081ab1ef2057402f86b31f4e0d2c1c89179229e02343ef87e50fc6237c41e888f109e220c40a818d0b623efc3a38fb51cfa3ef28bcc29b053245fc7df46b39f0e06ac7bc805f0a9a43dc7df86b322f144b689680d4a30317ec30b46b38d66205a8bdc817107a21841c084ad1f691c2e07481208a9b153402d80071cc63b44705454da0263de43858fa70a9a3efc8a78f871ebe45e62d8815d031a0a6c0e08f94a2eb3d7c0c6514f8b720d2c8a7470b8e1600d47f79173829a3b72385c54d00c21c2c046511b86860a7c7ef9167209f413c42f470b9f7e1f94359c83d10c20ac47da454d9f0e06ac7bc81c11f2a1acc7d3911b0a991ace7c3870b03563de402f86b3113e406e001903520363ed244fc05f01191ace3ef87e50fc6237c41e888f113e218440a86b31d6145be42788df22c31f7c0464741882a0dba385d0131ef21c2c7d3911b0e823e1a88dc34b0b6e337401880391fde3e7c2c683c307220dbc25c84bf106f104c20085088e833ed402f854d22363e522a6cfb500be02343ef87e311be223c4278815106e460402f815d0b6e0634162854d0b5a09847dd87410d1e3e7c75dc58d1d75453e01c9172a27f12e4284511ba30e0232385d0131ef2017c7dc8fb51f0e1c2c88d513d8282023401a8edca237017c88d501ba0363c7a896c2131ec1446e0468003203640d478f501b8b66017c2568fec8e171f8c88d888f05261c2a807c21301a507de46f884f2061023e7db808f03ed299e09b8edc811f15242a1808f14ce3efc8098f792202017c14d913c94cf43dc04747198e3615c2158c0612211023e2a4854305623efc8098f7900be023c3f1888f102a063414d8a668563150c38c8fb50a92404c7bc805f011e1f7c3f188df111e213c40a818d052646248ba8f95098a458c78f42ad855a0ac41814719a27e3e9c38c85732036403a38ccfb90afe3e7c1a4912d0b721c62896cfa7225a44fe2db914ea25b01847dc857d1f7a3ed404887e5107a21848848fbf0d76151c2a187e50fc620f44478861102a0e048b084a9095a44b47bc501d907a2362468c8df113e154a2fcc8dd11a109fe24d827f0dfd0d5e001812083ef3edc1ab85f903ee4074880d1791f2940760fb8fb50b1202443ef87e50fc6237c41e888f109e220c40a90131ef2057402f8e7d1f7a1d1c75c8fbe9cfb16e473e83c31f3e0d0401c901c9cfb0d2c1c8913f08fe39f20fbc1f714cf46247ca41f794ce3efc04887e3111e20540fb8f792067057402f8eb98b623ae20fbcfb501221f7c46f884f0b72162466e916f052645440d58851231a0f0c7cf8341007240c41ac8fbd08fe07dc7e042078bfe18f20fbd19320661dfc10381f71f9e44041814091811e0004048516f8b7216243ef87e311be223c4278837058a09848c685f722de0f0c1a08f9ea2df16e42c485f707863e7c01c903106b23ef423f8fc10efe1562533cfb50b720d2c5338f7900be023c3ef87e311be223c4278815106e45ec7ca916f22e545ee8c0805f02ba16e42c482c5031a09842a685ad0e823eec7cf86831d770f0c2fb4a67a2f63ed4533800100ba024478f87df098a0acc46f884f22e9299e7da85b90b12023c3ef87e511be20f4427888314ce45d425484dd231a11fc2fb83c31f3e00e48188fbd231e3f02533cfb5011e1f8c44788370fbe237c4278293058a09845338f9f06821d023fbc34100720d622fcc3571f6e3e9c1a1806123063de42d985f9229e1d3c3a38f951f7a458c78f808f0fca1f8c41e888f10c220541c0916709520a4c3fb8fb49d3317fc335470b902a459a2fccfa70b6601841a191911f2a17e401a8edd1f6a3aec256918a8bf316cc0ae80610686022c74c87df0fca1f8c46f883d111e227c43088150702459c0c582130d663efc38585530bf219447dd91958d0616d433546b38b6605740c5821306861aca8c8cfa70b6601848b18f1f206a16cc0ae80610686022c74c87df0fca1f8c46f883d111e227c430881522ce062c14d82132321460e7db91951f4e01847da808f0fca20f44309109230546567db85bb06ae162480dc083203646342fb5193a0661dfc0ec91170ab146467df86b38b6e45842b386b30aa619447dd86830cd5463e35d877f0df1463634b8fc0a25b1cfc1598f1e86af3edc7dc912d1f6a404c7bc805f06ae3e540479179230f)))) (q (q (ReplayFast.packedGroup 6 0x1e3c1138fc08a8f3e1c6d58fb506fe0e4c4008f79011e169c7db8f9f22ca1f9441e88ad0ba6175433984a9110646347de904b1f723a0c705815d0fc6223c40a818b0426151c3ef88df0f9200d407480111fa2027c73188cd80f2033a400d03503391e0e1a085792001130601c808c833b0dfc2548f871b56023c1c984c100b2017c02e805b1ef23c7c73181610b8e13141148fbf033a0a4c466883d0fca02440038ef11c15130626081330726023c2e5878300fe07323c1c37f011e3ed47ca83931b563c7c4008fbf17fa170c25c84bf09820d2c7c38cdd1e0638dc2a185a10b4e175c7dd8f790ce608ac0ce872b0e6a19a43028603055a14247e087830f7538de0478fb71c6e3e7a781cdab1156223c3f1808d029a3fba5fec08f0b96299e0b081cc89833e541c98fb51b56023c1bf84a91f0e3b748b287e50fc620f44478883115a236440a918d1f7a051c26284c100fa3efc2d18e7d119a174c82585d51ef20a4c2a28fb90ce605842e3819d1e76053c7e0877f0f7d0e4e7da8dab011e0dfc25485cb1f4e0f5c1a185a500c20e047db885f10b23e7c44788dd11561f742e9904b011a15cc7dc87411fdd0dfe5fe8f65026e2ff47c38dab034e3de402f8f651b563ed41bf8fbf1dba299c7d3807d0696023c2d18bfd22ca3edc3f28f9f107a22b42e9904b0baa15cc2bb8fb90ce63ef41c9838d0ac2157c7e0877f0ea618e41ae86f89d073a0c7814a6780c24424748916486ff3d945fe8a6717fa3d941558f871b56023c1bf8fa70b863d3c0d38fbd1ef215dc2d3805f20f10dfe01a808f00c23f648b2857706fe3ef47f68f789ecb3c7c5fe91531ef236ac7da805d227a023c2d387e50fc620f444788ad102a174c7fc85771f7e3d947de515397fa40d60d38f869ecb023c7f68f790b4e1f943f1883d111e218440a8f6505263d3c2e18fa71fff0d0c8a94fed8b8a0aa47a74fb780723f5c7254f3b82c208ac2ff819d0cd20a4c3c787129e0708047814bfd811e172c5fe81cc900312bc4004bfd9f6e2ff279bc4991e6d38de029808f0ba6412c2b985771f723ef435d849b20120dcc30f8f3b0df12ff67da8dab011e172c7d383d700c23fb478f8e371f7e2ff47bc903506ff057404785a506861f943f1883d111e2184456881506fe412c2ea818b1f7219cc10991929c6f018404785a5221212ac42f8859136a223c46e88ab0fba21ec2e98e4b011a13742b98f9f006238da5fecdab1f4e018404785a50b960f5c7da8f871dc2465c1248229230a3eec731885f10b210ac44788dd17fa22ac3ee8fff0cea174c8c78f9f1f7215cc3a04fed9f4e3ed42568fec90030a7440088cd8b4623321acc34106b146660ae818ca03705742d3901a9fdb023c2d283431b5601841c0885911ba1f7404680031fd9465e1158ee0a263057487b82192261464e3268fbb0b7a3a628c8c7990e71463e7058fef231303640454ee180f605841598ee0a30b08a41158e6321ee3eea466c8ad11b22332400c83d0fca20047fd517d8aee3d028b2c035011940d681a808ca2a712b41c0513f89224594439427f8d76165c13f50138bfe1e643334fb780fe454a7a5cea3010d213e25f913e811f3edc8c4808e87170d2c1c547ff869601f42628390871f01a47a541238a321282047c84f1f6e16e404783950696048c039838e824745f47bc8f95109e0d2c04783951f6e36ac02f9185002601f478f829902463efc2d88fb5095e0ecc80e8f4b1f3e3ef476e858d09360dc2091d1850042004c0918dab1f6e213c2dc834b011e0e5466e8fb507663e7c2c6837106de14643ff84b9097e1c7428483df0ae11ffe427834b1f6e023c1ca901287170e541c741239b56023c7db81230b1a3e7c1d98fb482473e546d5884f230a01f478f917d1ef20a6402f815d1f6e16e41a5808f072a17dc0e3868f1f7616b40c6881311721ffc1c584a90245407602f85b120394616427808f072a44cc7db517d9f6e213c2dc834b011e0e5403f838e892f14ac24b500784d62352457c8df115d235614d8e491cf922de46a88b6909f3e9c0478fb71f6a0e9c6d581c31f0d20e67a59006901f23c441c82ec835f1ffc45c87e0811f3edc04781af231201fc7bc80791cc601cc6d5807d1e3e01640118f95109e461440750138b720e2a75dc5eb0ae1203e14c815d0b720634407881311ba22e43ee87ff011a3fec01c84a91f3e0f0c1c5484f9ef23e5478f82991f0e213c2d885ad1f7e3eec3478ebb1f3e00e404687e3111e20548be8fc09d7716e475d484f853205748b1818d01b2203c70588dd0fba213a0d7c08f1f6e404c0a281aea31b122426e41af9f6e06bc047518786260c0a0d7d013027606bc7bc901300b23c7c6d58fa70b660d0c7da84ad0702216446e87dd227906be0d79012a2e712b48b950f78b5610ac75750139f2a3e9c809807b025604a47bc8fb51d723efc87b8f951f6a3ae47df85b70e7e1aec0998fbd1f2a3b74146826b15b5460e2b3866aa2e70d0c8b95013a0263e9a8bdc315050d404e78f8f95068601647da84ad20263de48b9c5b322e6153614c9166811f3edc0478dab22f615328bfc0690b623d2a741c77f1f8115360478dab1f6e05147d3854d1f2a01ac741517b869616e41e4838ea03b39f435a8717203a205a253c72b0575128e25184f7094d3ae60368eb8a2f31cac26651758692) (ReplayFast.packedGroup 6 0x127c28184188a9f37fc78e84e181b6109452f4121800600ec3418139024223642708fa71f511386031813f057a3e747d58e091f463b6c1a0803f1e3e15e424380a101d22134429914300223bcc453854f09c2110c2e648d99bfe3c8c78e8f1b0b4a1094033803f11b23c7a15ec425095a2fe2090c00300761a0c09c8073057a0e4409f8145057639a403181211f423f0c7e28f7b1cb63e5a090c0631daa048406d8e071c0a383c72d8e029dab3f247be829f1f59048676a8f911db23e647b983410af20a7c0904ed59e4e3dd476a8f7f068215e414e8121895e0482793c299149939a67918f191e363c9c78a857900ca1c4272dc5790e211a0e76980731c8e3d6c7d083ad1f8500ee09c803b0e7e39943418e670386396a341ce43084e398403584ad0b4a0e0442e8b69027e38d4074811e884f390c03982bd072239a472c829f095e2ed460082d5057500ee39f8139000600ec2128f9f17f100ee01d858d1d6201248ba836f027e051439f813900063c747048fa91f26036c52f8427038606c47bb868305320aec7d88fad895e2ed27d3c4251f4d24261b7836d0b2e128201dc13f1ec21cfc09c80031f4e109478e8fab1c123b6c03180db014203a401d890b1212298c0088443114a175e2eb85430ba93e9e5fc8fa31f3f3e7c6ff84ad1c193e8e7048f9f81b6297a7cac299095a0e327c3c4ad1ef5109e21384251f5d3de624d8ffc9ec301cc3fc4eb180e6391a39fc0931ec23ac472380031ef23e12341c5190b1a0d242da873f0942140c239841d0d0617fc74c86670ae20cbc0b182388e7f16d42c686bb0e8e17dc39f87390cb20cb444b816505693de61cf8f889ec3070c758c0031ec201cc7584f6587c202b27b1ccdb0a113d8600187f91d613d6e1db83ab1f453d3e053840106993d263a08fac9e8b16947574f3b8af2174279cc6551e63413c71b4f1f87da394a781c7630d761d8276fc59306dd3ac67588fa907423f0a76ec87303153b4e7698fa9072e3e82769c3ab073e3e7245bc8b70cad3ac61db839f1f550e462e383909c8f16e41c84e458b8a3b7a478c5a71ec5239602f8f6091bf0ea47ec48dd82be3cc23e5c7670f951c462d387108b5716ac89848db80be235246bc06d22e523161878f4491830c3c888437b86920dea45cc3a522f9228e14d901c9143017c803489980d2440244bc3492011223e036911a911b0d0c7ef454d80da1532004c15b001120d63b3883491171db4723484b886e39120b6c15b02d905ae0ad816a82e3056c0b8435586820d521adc34106b50a9616182a4830f05740c3438186860e020c5c15d031506260ae81888f2f1da43cb47938ed21e4a3c8c7690f211dee3b3877a86fb0d0c1be477d8ece1df23cac7690f291e0e1d887828f8b212c3e247ef90961fba3f9c8990fe521a644c8896907b226443447e5907a1f923e8c88f0fa1217e447885e90cf230443348639182218a3f5c8c10fd51ae646d86b88fe323943f842ed91ca0bb2432c8e510c920ee478883a81d723c4075482d91e220b2444c8b911ad1f9e46f87e68023237400846b9918a1ae22a9c8a30aa5221e450855289e722342794885911213ca41dc88509e51fce44584f28fe3221c27942ed90760bb2075c7f101d51f163f980ea80231f1400847d18fa20042741c5b300da398e2128eae9c73019c87b4e3780da459a15ec34b05790ac61d382b085230d2c1484e0b82be3ce22c0c7711da505be2c0816e8cab01b4758434d869a19523c5c76d0f15002e1a4800a815301dc05446c78ee21b1a3d3c76f0f4d1eae3b787aa8f5b1dbc3d643e5869a0f920c1c15f03050db61a4836c86e70d241b946078ee6181a3c4c76d0f111e1e3b687868f0b1db43c2439186960e4212fc16504bd11f61a7847c8f1b1db43c6436f86920dba1b5c34906d51ffe2e187fe9b570cb471c48ad80fe4542441c349229120e628f9118902f3ddc7ce87fd8b4e1f221bdc40906dd023e2d2834320820dea001c0030272023a3e4c3b10f91151e3e086e70f7d06362d3815d0a8e0632047c003011e06a47c3408f8ffa023a267c6750b990e36034815d0e163d247ad4371869612a41c6408f80063c7c7bc806906e2023c2d38f95099e0e547da88390696382c00144cf9f6a3c7c1b8834b0006023c7ca8dab1ef205742d382991eb6205c41e8883115a392c2e98f9f0ae60f14267847f09ba382e25484af057a3efa6d5cf870352000a66ec07310a11e0e021878297fb16fc42848d9a0a23aba3a0c5930e8121ee195910e90e720f440b4371800604fc1b848598b7a4642400ce9f0ba11ff60a280028fc714cc0a743719f4e023c7da83a51dba16941a180030fc63c7c256838110b2237443d84dd08fe12242438fbd1f3e165c1a48049013a0dc23f1c13900051f260218e4b22561e0a388ce7d0a8f3a7c2e94393a07e1742001cdab011e42f4001437f80fe214213fc48f044f224c0cec8e510e5000e6d588011ef2017c0ce82271dba462c1138edd1b563ed40ce88011ef2023c2d38f871f6e3e7c00185d30baa412c2bb86731f723ef47418fef011a1f8c44788151ff23efc3a4827e800736ac1bf84a9114a22ac46e888f0ffa1f8c0468003023d089e6d58fb506fe06741c988011ef2023c2d384a922ca1f9441e8883115a23648c685d30baa3ef42a286730a8e3c7c2628fbf0e22)) (q (ReplayFast.packedGroup 6 0x3d244308e2f037e37d47a58007800e02427a5cf49037e37d44308e2f00660232793cf49037e37d44308e2f006601740468f4921d6398487485a11fa622ac79390db0cf21752793c7dd1ce223e47a58fcb037e37d402e8f4921d6398487485a121c626b48658f271ee73dd485a83c11ee53dd67e988ab21d6398487485a11c953dce3f08ef30b3601548ba847f1e920dc426e4f7180aa45d27adc0331fad3d2e73090e90af606fc6fa805d1e922184717803321d616848344f499cc243a479cc1bf1e4237d2793ce6121d243ac03f8079202e3c9476248619cc243a40df8df510c23c861de90e29c0f381c0b84861a0ca06fc6fa886100b63b1402f901700b208a477848619cc243a44308fcb0af63c8487585a1037e41a46fa4f2384260932430cf21037e37d44308ec500b602344308ec51e4e4192430c8611e46432a793c1bf1bea016c73090e921d61f7447c819f202e3c9610c8a609e4306fc7908df49e4701e47684edb87820dea430c1bf1bea01848758e6121d216844308031009e013402590b51f963c442bc8edb1fae174276dc1bf1bea018476d8fd322c93b6e73090e920ca19cc2bc881510163974004908703c609340d3821314c2405a430c1bf1bea01848758edb1d8a16ac71c901710c2217c3f288ab011a43ac762842b1cc243a40df8df5006e3c8c7e590db0cf2037453f819f0d593c8e73090e9037e37d401b8039006a3f2c85a8f110b3610241b9849b21c622e48764f21806a05347884edb814a06fc6fa806121d6398487485a1029a3c448b287dd1db6405c03b80d08727168433c84230725398673090649e3f16341e5837a9e3b014c7bc437b809e0dea78bc58d1cbd39ee03f8e7a9e2b09a478b4ed58b161d442fb4ecf837e021c6fa4e61a1d606fc6fa8ed51d9e38bc01981ab202e16b478a8e611d8a036410c8f4b03153c6e03e91329cc306fc6fa8e612196399475190da9e2b43ac0d590170b5a06fc6fa8ecf1c5e00cc76a8e691e293c662c38e769ccb16e47324e698b5a00cc06c8e689e2f16140b84f15a25a3b1276dc8f91e7a062a76cc3df0c0d220644082c49dab06fc6fa805f0356405a703ce0701f93b3e87581ab202e16b40df8df500be06dc7e581c1210e3b3c76a818b1cb6084c10c8f6f1d8a3b5e03a8ef09dab06fc6fa8037102a3f4c046839517f3438c1d990b5009e2fe2767c1bf1bea436c75190eb0356405c2d681bf1bea017c0db8fcb006e070484390db1cea3b140528ecf011a1f7447c8e5b1ede01d40674e3b9c7605aa767c1bf1bea084c4724ea38772438a73ac5ad00be0374734c21901163a8c0c54e67a16a06fc6fa83b321c539961e382909cc306fc6fa83a721c5397e1e1836e87270e4c7574e5d8086099c0b84e5b80d20a648cc4e59808a0e6c0b8916d1e81394e27a84ca9c870c4488e4e35822643fa707c12701e9383602285871c06099c704c8570faa05c2701c48706b106fe0df906497f316341bd41bf837e380a43fc9ad095a1e0e43f885c837f1e0c09f8f11038606fc0da90e9210e3f2c2d38e4f22da2fe2702c1711f951e0e1ca87831d8a019409f8f1121c6070c87483a50b4e432c03981bf036a421c7e58e4f100623e40c5821917fa43aa6ffc073226537ee34990ee8f07070c8748dff216a37ec6ff8783216937fe04e8049036a3f2c0e190e91bfe38bc01e857b037e421c0d490171c0a3c447bc813521da3dbc134806902e2441c80d4e05837e421c0e190e921c606d47e5857b1c0a393c8a688a717f2173c1db867308ce436a703d14710111e0e3c181c321d138162d38e038352405a3c1c1a9037e06d47e59017210e380c7888e4f101621543c190e29c0704d47b78069057b0a6415e4dff814a01bc0684dfb8762438a5fcc1b51f9615ec2e94bf584623bc2530c5a70315108602f91648837106c27c842086ab010c1aa49b18b6601b447c900f0315109e2138e74935b01ac7ff48d98db215c242cc53b10a71fc4449484d84a60a1a40bc25b0b011cfe0f085708e17126c1b946838e963e3a2a7c3eb1ca50d56243835489c30cb418144279de621721f6c069203500ee04e803a86fb1aec3a28858857b15e40c641ff8aee174a090c58306b100ee7b0873f027200ec0908e431cca3984256806b027e051471a81b11cba396414c85b30e163f841c0412180763d8439f8139000604fc0a281b1024207fc78b8f8900ce1094256837d10ba2da47c18f711dae0a6438541ff838600ea090c1c31f0900ee7b0873f0272000c01d8e431cce399473085a5095a01ac1c0885d1ce23bcc45284df14c2116c2eb403b80763d8439f8139000606a47c28f171f12019c21284ad14c20df442e8e711f163bcc45285d708b6137a01dc1451ec21cfc01d8139027e04847218e351cba399c72c8e651f2a3982090c00302423c647c982bd1f2d048609083ed084a3eac7d48edb03fe3dda1f6cbf907da3e1c7bb43ed85323ce47d58fa91db607fe0ff8f49102d04867908f1d1d9e3c8c78a85a71d061f247388f1b114a1d048258f2480c70a6479c403b807604e4001868300c637ec72f8e431cca0fb42138e61095a2fd409f8e35090e214c5ff4063800600ec341813902423ac409f854f00c63ea42708e0c80c7018c00182bd1f3a382476d8341007e02841f680e9090e0d544268011135a26c4429c5190b9b) (q (ReplayFast.packedGroup 6 0x21d643a88e69fa304b415c4fcb82160a1a7e4c0af03d1209e10e882708653f1628b877c9f871b0c3474fc18e4a1eaa7dfc3f709d614da7dec82104393eee2cc85950f193ee60ea81ee9f6f0c6c8a248358a2e20d27dac6cf04e13ec63da86610c853ebe1ee83f69f5b14543bd4fab8dd21e22103c591040d22fe29888be90eb21d42494fa783323caa7d1c6290c3a15c27cfc3230f253dc62988f709f330c34367877a9f2f192c3ca4f9584a60a2a7c9c4ff08393e46885877a9f17164c8ba47f38fe623aa7c3c7ed0ef53e1619a8f83a2161df27bfc649117d3df672f83f091e723cc3c94f7b82261282138c30d04e21dea7bcc59706dd3dde330832f047601dc11f4f75a1f61e527b9c47501e93dc632487949edf238c3bd4f5b82160a2a7a5c77f04153cf60b982889e7311c42644f2d87ba10ca790c64b117d3c4631691449d9f23ac4348536917f22fc3ca4ec58b863d32758c86f085920ae329879484e320ac1384ea38f2a21bc2194e9385fa082a748c70f0f25399e127880e904f209c4384e638b86337272fc83d11d538ee1f285089c5f23a443383f69b43063c11c4d9f9c5e3684036806b1b3d36867178daf00d23682717c05d00be01847964e0580be0e9c2d9808d1d220e021e4c3c91d61380e78a8269110137ee0228f15227640c26fac5b30315208e109829309521522347c0ef04bd1756109854980ea1522059c80b1fa6001e003808c80f701ec05985d5046241922eac0d50165126619281d505da208c10e43cb80f22ff2090c03922de40c205ac48d024102ce059814101690dfe1098222837f169c72540b5a10e0f2c0df8df51d8a016c05a90b50072126404587dd11f21f7c8a6837f202e01ec2ea8f6f0532406c44c818721d2084c832868f1eb5175609980b28933438c03d81bf1bea3b1483280dd21b61a5405983cb016a42d401c837f202e016c04687dd11f2050409990871ede235c80d90cb21d20f1c23343cb9cce02d605a8e2f029a02ca05ac0b300a60dfc80b8ec5037e37d405a90e90b4e0f2c7bc90ed0aee438c1de90590ba90f2e1bf9017037e37d405a90e90b4e3b141ca85d50fba23e402d919909320f2c8434bf98ac2460a24cc37f202e02cc14c81331edd0f2e0a080b2816b3b140df8df501b200cc1bf901700b6438c24c90cb0b660e9c05a83cb21b63a4c73140b58166438c0df8df50932432c1d3858d1d8a0364050803300a60dbc1f385d50fbe1f9c05a44998b1a02cc03d85b500a60f0c8ba8495093213fc8998f4d0d1b01f426544998166163402983c322ea126472f807b015e1074346846682d700d41d98e0281673c440df8df51e7a421c1bf9017006a3b1402d8e050a862fe486d80dd010e1f7c3ee914d11f2062c83282131bf609340f180b302d63f2a6fdcdfb00f502ce0df8df51e2200d4762805b01ba021c3ef87e703c607ec71780a101652fe670285431e2206fc6fa8f3d210e0dfc80b80351d8a016c751906517f2023447287df04261f9c8a6824d03c605ac7b88fca82d7099c0b54bf9a0ca3c4475181bf1bea3cf484380351d8a3ce48748bf90fbe1f740db914d11f23f2c7a58267042638ea702cf11037e37d401a8ec500b63b3c8748e051e420232702c37f202e3b3c8748e0521b641947888ea3037e37d479e9087006a3b1402d87df0fba1f9c8a688f91c9e29847e58213049a078c7b8c1fb1c5e028406c80b29d9f381486d90651e223a8c0df8df51e7a421c01a8ec517f21f7c3ee914d11f23d6c1098f4a97f306fc6fa805b1d9e023406c839517f238ba7a5c37f202e06fc6fa8ec500b6062c0c385b30532432c7b783c71e353a8e03d869520c9381678881bf1bea0dfc80b80351d8a016c03d80dd010e3f4c4558e050ce6419434790e90b4e0eec2e84e05a0ca06fc6fa8ea31e7a421c1bf9017037e37d478880351d8a016c06e80870fba23e43ef914d1e9643a47ad8213030e39c48a18e832196438c70190b50786293c0db82c31c093d6e12681b703c639b47e54f4b837e37d4788803506fe405c762805b01ba021c7e988ab0b4e0eec2e94f3d837e37d4788803506fe405c762805b1e7a43a42d3906521c60ef421087df0fba3f4c8a688f9115629841098f4b0ba219cc12681b303c600247e54f4b8af606cc7e54f498b363dc279ec1c120c93c9e35f825e9cc706fc6fa805b072a0f0c73190ca9cd31a9c162437f86fe4192730c59b00aa0dca430c0a706990e2e420833686ff0dfc0d590e886ff01ec2e08ec5037e37d41c58861072a0ea41bf90ca90c306fc6fa805b033e3f2c2b3c03701190e2e1c5819f1f950e2e03d85c10af62184865807f071601ec6fd807b045606fc6fa85c10af600dc3ef914d02e209840d390871e2a43b443090cb115a01fc3f08ef300f6455c335866d0952159c2ab8dab21c6137423f86ff0f621c02430cfd3115606fc6fa83a91e811f3e2b385570dfd01ee73090e921d63d2403d8fcb0af616842e98f4910c238bc0df8df511563f4c00381bf1bea21847178f491eb51756019805b231101ee87181bf1bea43ac03d901700be3d244308e2f1cd23b147a587dd11f239848748f3d14c101ee7a587dd1ce23c9c7b78f491cc243a4875807b0baa19e486d87cf1ee63b1471c90ca8bab3d2c7e988ab1e9243ac73090e90b4217523e7cf271ede01ec3e790649e97) (ReplayFast.packedGroup 6 0x1dbc46186352481230e33186650c8a230c9248201062214848fe5249865e1dbc920c1d906221484061910d042209d40ab48c3865e0c243b792410c1221ec92189dd14222654223867f063e4814461524183b2483a91fc6ed0ebd47b6331924123da18e40fe8591203547b6322923f23da491c0bf858b2035491e3318665248b0cbc3b792438622443488f82570ae147b6322923f0cc61994188832f06121dbc43d910d223e48dc12b857102fe47b480d86c906722104471877b0a2e145460d523f861248fa920c6630cca1914197876f248218e42c8817f203549060ec83110612082c0af817f221a095c2b8923f93ba28444e484470f9548f62908156a43f02bc0ab47338e66487a91dd22b002601248ab83d68fb31f6442352398626094c197876f0e661cbc39fd11f0e7e0c0a91bc31f15d919be3378156a46b03549188e8e97070c845c1523385ae2b5a87bd0f70ae12e0e18f8b82a2b70cbc8ad51ed86c61bdc2ce428fa3da0a3a918cac3019a2cb2917c04f06e548b62078464a4570f641e8807322ad48a661091f91861489e2328c1520a5105e1ae8416a44b0d7c2324b7d8c1e2df2911c11902ad48863328570a43f1cbc2b8521d831e02740e7521b81623ebe21d8faea43302741ec521783ba3b6290ac7630eba17a438c5213863e1fb2908c4470cfd482e290920aa41f0c5c061820ea41b198c76c520b862e030c0a08156a413198412386aaa40f0c2441a88c511da0b9c902c7db0671480e0ee8606a4030b0416f51ff862205cc12591c7051d47f608581569f8b18347e251fb8226128a8fcc11923e93a4e1258e92a3ef0d7c2ce51f586ba128a8f9c2531e4947c62b891e503360ada8f7c17b0ae147b617e8210a3d717d43b151e988e246e28f3c16703d9479638f87290ae1478e410883ea3c30c44123817f23bb076410551c98cb6197c2b850bd8a4242f2790c3291e41125e3b4849681fb010407e51ad874246b28c8c5a7232144ee1d3913a816700f4059439387420e4a72cc5871cb1458e02f916291bb014c46e50eb8dde43aa843c597210d3e5e1948f96a37314747bd44cf8b42133a8d7c577229144462c291ae9fa30cb47e850db88e23fb2412c53110493d6e01a91109e7b147c86d4f2586263d6a3e2c3111e7910861de84208ed7017c792414982921f12075c14901d51ae63b586b8a2d309148ee4e91864e3a427dbc31523913c660228f189beb01b46fa4f998a463eda446c5151f3102d61d991688087010c05a406b80d6223272ac7ed1ca909e62ca91b881df09e4077470b8b2e1c2a81ac52320690e4603f83909c17015470551df8eda0c6c3c686310c3e142423b8570a3bb0cbc3328193224d419678e9064a3b7143c227853c9eff14ac2218f7e822f045c0ab50eb84a6046487551d991da1f6c10651d7862a044c37a828a9e57063c7954e918a5e3a428eac3070665421e1b58521210d2b8e1938ae2a3a714ec8e8c40b0f2536861958da0a39f0c8c79051cd87ba144c27951cb89ea13f47bdc6ef1ef547263748786a38f0bf417891c582e6082a749c31105b205cc7498f3ca3870be4177824b0c5e083a8e0c7230eb946fe0298f371f1546f631b878aa3770cbc33087a88e331c8438c51b9809a08140c1441187fe104428451b7807215e446f51b5865e03528d9c0370af6237a07ec48904da03f2077c0ef1e4d298602f8a608e17014c38544cf8aea133a6ffc3cf1bfd46c62df8666a35f09b40b851ad80da0e4a8d5c01310a12006400818aa353199c3918ec4a34f0a640c651a58dce1e228d1c4070c7116ae03685aaa34301142c38e6c9d67008c7594e5d8b0e39728a8c3c122a1467e1e0919aa33b17fc2df86870cd545568aa877ca337101c4415197870a132234dc69b0b1218f28cac5bd0cd5381e2c2826d1c0d464e8838e6ca32315d42e8518f903621128c5c723098d46261d388d6a30b12b4702513d8b660e3a7b0c4cb1ec10f362c98049079a44f28c1c5ff232945f63d88788a2e71b6436350eb859e0a2a809c05121d51a1634285bd2025001e0198006a2db01841c051678bfe3a9a8a9c34906960f528a8c593227945262d185d2a27b101c1b7513b80c20232898c55f0c8144b63ea8552a23712ac70240b3816605ba88cc0df0111444602e8086a21f0fbc1da8e769117146c18a888a8f0712ac3c19108a21706440c99156a207063c16881cea203044c313c2d7028d186e30d86270ae143de1a7834b09913ede3db8fb690871edc18d8523206a451436c90e885430c7c150882f866e20bc42150ef8ee6180c28450ed82c6058411c50eb850a4022874c6250c3215c2871c6e10de615c2412c1d5019a0ca43298824a1b718ac20f50cb8a7e03843f7c7ef113542f60ab8f1d083542d62ed838307a1421e2cb8f1d22ea41e6060815683e3140c27f84ca83db07c417081eca0d314ac584506588ce106a82cd0a11bba0e7485d4df3875e0eb46f95051a14e372c1dd90b2a083065415d47f38ece1fca81ac31b0f1140762918fb6a037042c1465017860e3ee2807c5cb0ebd40262cc8182a00f06440e342418e4614cc3d5423d84820be411e500188da20ea7ffc18f05753ff63308fe08fe71fcc3be4fd18e6a3f427f7cba305862ee27f6c10d093d3f8619787ac9fbf43c43c947978ca6440c3cb4fd983aa2312473c47901e9))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c2ce8309067221143f5884111c620645c8877504c21e3c10d831302162d347e2866f0c1e1df42858157015e3ee4561466f96de2dcc22c85210cdd30a630781d503d52e468ad8253043e0c4418483391082238c0858f251d9230a23e2c7c5172145c6061923ca2b7042c5c1831106120ce442088e31d921dec364817305193dde420833892d305fc376828c8b3b1dd4130878f043625a4918810b0626087c18483391082211443287eb0b3925a64b48f76a2531ed43214f77a4621dd4130878f04363ddc894515782ce3f267e48156a2532e0c1848339021621143f5884110ca0c4c2cecb1115562cb4220859d01c22c7c885c0af247910be2208377085d41e614388c3851a471c36488c29f971b247c8c47111a53dde5c1830906722104471831102163b243be877b0c121b248ff4ec98a16145c0ab80c3163d3a6e12a910c9cbf40447b582992101382641a8e5f0b3930e608a907888271ed43b0421ba4662b5c5a9821b08262d3c2f787b50ec61d84377809d0216051c1198ee107aa0f5c0e6845d1cc130c6039814698531b243bd49698622094c4b446f98df20a2a082c105022a00ba60dc2472389104e2098b4e971f13d40ab4b7d8be6092490e4b7b86263bd25bbc253065e1dbc88648c38c121de2209c21b16a648cc56b82490825167628b86152435104e3da86611fc21f8c2f7832f0d5e1aac22e841323961d8c376864103c208ec04e910b07aa39840e844138cc207648ad8f771da2445a10dc21b169d087e1908ac2843716749198ad716a6086c209821f0e96230c126809d039e3b8408581469187087c3a2882182e6406a10fc309169a230c5c18339107e208410f4973862225a60b98fca843f2e0c91880d515862bb4596864d1d36087c14d8ec89187094c19682b7030a48c45618b2d06420834326883f1042087a209cb4d246203547658ac3081b1934596421b8b3a086c10ec55522e1086e5a98ad724661674206879f0f3219143b78413043608742fa830917060ce442088e316ee1d7a10ec30917060ce441f882116f62e440ea821d0f8b0334616421b8c8a094c15b818502c217042fa821b0ebe0c2436e8b7711da1f6c10689730ae218148c3421b96f62e4419081d5041a478c10d44138f3e1e643b787c50bea0c24322841317060ce441f886d1082238c3af86c90dde1dec27284e30a2a2e3c61480cd088e10ca3e2c31104a60ae415b81730f8a17d414386dd118604d48a948c38b8205842b885e983ba0c0a209c3091722083442088e3249e1b24377877b0a2a30c2206c40d0ab630e2206c40d049a44a45a685e920cd10362fa87630dba1d843d187a10e4616f4188876f223e0c2436486ef081a15c44b99113041a142c7c8440d86221dbc2ff81dd0c060c0c91d825504ee11f4108850908261034915459d8b3a2d3a2f4c60f155516764b48b5315ae48cc46185e916fa230c1848725246e0ce442287eb0e421d2c3a287e3065e306c2ce91f302f647dc9149157242a020c0d48243018e038c21a8c1506be48aa60dc94f16fa1c9438d87210e961d14461832f0ede306c7049241244a406a920c2fd05e61cfa914c191012e0732912c7210fc60cbc0af81b5033e1c64121922500f20f541eb84651fd63b62912d1571d160f541eb8feb0c0d38263f1809d03a2073c0af910b0e320f541eb81e108ca101c704521587aa48941eb51f785fa0bcc14451f382f602740e8459d86122dec9228bc9240e0d7c18f83391082238c91485150efa18240bd859ca1bb04cc1454e099db2119460a8ee898370c245bd9245141a2f2490381e107be0c7c30383390c1221044718c1b245117a619783090ede053c27e894f0bd248dc19c884111c62d349278b778d921bbc5bb45e984a60adc0cd90dd247e38242f4875ea1bb1bb436e8e0986261cfa5bec94f16fa30e62ae85572429306e28a877c96fb0cbc3d48643246e253c7f084ff06121dbc92483390e3221040f0860711c618243bc86c923d525a65a98ad724660e5460d83e712d21f0c5be857306be30e4704817b0bda47da61cc35f0ae60f9c1ca91f296fb1f0c331866511860cbc3b7863b21ba095c61c8b7d044a461a5becb7d20cd38262ca85891c1148fe12b86c6a3e716642c58e099c1208ac04e81cc96ef1de43bd860f0a2a2dda4b4cb5315ae48cc920879912d217a491f496996a62b5c91992410f32198c33288c3065e1dbc92991f3249e0c2436486dd12d2183c3bc924911da15c43ed899512d70c7c19c496992d225ac2b851f3a3e60cbc3cc8253056e058433186dd129e47c2929c6630cca283436e8799249f17d43af4e099f1e40dc78c80451c11490619792410cc6199486e85e90dda1d8a924c313223d28365068a110ae143764a7894b0ae1306e32288c3061218fc86e87c30f32491460a87cb16e6183c7428515183617d473750dd88ca0c249228c150f9643743078b72a48b30849038b7aa483095c36e84ba9187230c920924f0f86492431a86230c120c243b792450bbe1c8443d923706722104471877924a31b243af5245929e4912927c311065e1dbc3d4911f129e492431186350e322d3a926c77d2497481447652418ede21ec91b83090672210447191fc8fc71c8c3f152158dda485291dc465245648ec1b951fd969a3f1458f51c583b20c448e251ed84aa00ba461d1ed065e) (ReplayFast.packedGroup 6 0x4a96362847904bd4a8e12d82b684df093c13741a1848a076488e82090c4218cc0af876d046a0c0c94a81a0a54309140c7832b224d11ee23d86c68543093c150529f813a17da94ec1d1013a4a662338a1120a54a5e0bb815f048a4a5c94c529b828a072a150c2c305414a662328f9320a54a5e0ec8193046e15c43118ed8a52b15b4016825e8343064c0d281a10ae21b64361875aa22b093c1619114a52705d4948c09903a14a3e0af816103914a360bb8700a51706d40a351a58a364692944c3dd087610ca943c25905714a16223842ca50707b456b52819c16128a93fc09d028d49f61d385b311c949e628f9278a4f707240e7804720121d8a5d5cb9b17562ec27d6c8191f5949e631892778dca1e12807c32d201d236628f878b0f12187c31888d8a4eb16e42b852738dce1e12795c2591e55475619091d4a4e31dbc3928643044a0c0c12d92210eba162c3b0526fa2b2140c71e482f905e0a92375c6eb0db648825d5d0f5175549b62db8742a22b0ccc88a826ea4d7162c37d52698dd615c2933c34f0692127236bc19304851b4e36b85450da5499670e8dbd01b23a52740c3231ee1385618381ea9b6738546d98e80a443198c9105263860e07ba75bc19f0485389e75b8e2701b2376a92dc94f005d3e4e60a8f93184130b600e80130189286e18a86f50a361e32508ca11185a11645fd4a11888e496a4eeca1b142219244ee526183be02f47b2525f863e0cca3bcc0c502ad07960f287788c7f163c2c5828c881f103c31f525d88e245661ae9158a4b711046034077847e08ec03b8ed0a1db034487652598b2a18ea8f8c19304791b7612986ed0dba47c28bbc77322ed45f6920823e917f192422388be9fe311c428c835d0939385e09f81ce8097012c026828c9b230c54374917c987b14647f840db81b6364406c80dd1c2d30e629083131871045618981151879495e8789255860e0ce2929c15f02ca0a22924c6ef16f53f061968fc0a48b0a1c2cc828a889b10ec2268bfa9d13046c74451ef86520334329853108760f74413411982322dec146825723dd1e5e29887968fb31f645a9523d8a3e18ac3c65225a44a1df291dc323067148e60ea81e8a4671c9415c522b8bde1d8a1f5c3eb1e31489627187948f031e04046522389ea127a394c7290ec1478e2da91e2a43b10ec90dc0cd01c148560ec824504153a8e2988ea280e301bc03882389f4f04a47d34db381b236ca8ffc3731cc2013c104470d862205f438651fd8b8219a28fbc0d5015947ce2ec8760a3db11dc38e86dd247d479e3a887b8a38b04e47a94825862220926fec39b1b9936d612982b49b2b47146dc4d919b2a37f406f8e8681b736546c880db1b69478e2db87aea21b443471051e18b6e1cea8c3c47d0a113a26041814684eb09d41814e579d3a0a6472b41ed83da2c0270cc5f5039936de70c8db701b23a22314c62923c11c3605f82088e13147491141558e121c340aa417f84a605fc43d8771230d472e75586d4a2170c243bd500f8e6a1eba5b9c6e90b3b1edc81a41ed8b3a442c0f68523062a403c1918b4f0dd240d43c68b7306720c1c5554b73908220645b98aaaa2170b5c0f6910b0dd22d3a885c10b062a442a8e3c62d0f6e3eda8e2ce1b01b23a3a8c3c25310f60cac3b991f0a2b71bbc889c1130519443606c8dc092d70c1c4b5510b8a46406c0ab82050f1941e637487b12069403e5a781ed0dd240d43d88b5283db07b45a84fad8c1207ba7bbd017060e20647bb440d958610345a64f93887630b2792c07500de051a5b9c10b0626148c0ab80af0c121dfc5b94ec9a2261f1a61ec179050d2e46315878a905714c441541ed83da167616d8b4e83db0c242ce81ed04a60cac79286c917220c8c19c883f1082063c87d88e3056e1dec38284e30f252e460f682531e4a0c4c08582870b321674195894f031e0adc91c8b529707063c15b421b8262051a0f6c21b1706042c1898309246e0ce4420881911c62aac41a8b1f0a42055c5a680af0c1e1de45c881ec97072e0c1918309067220fc42090fb11c62d3c2f88b2d0a621e4c3828e6f0ebe2ce43648fac983704ac1c284cc98130d4c1fa4b838b3a086c5a9810b062609243308aab240e2c7c290815717062d3c2f886af081e1aaa5c8c167171b1b2480d4b838f6a2d3a5b7c4f70a06107a461c5f10d5519be0b291ec8437086c337832306120ce4188810b22e22104471830923f919be10d8309064619bc19c421b862216743ba826104362dbc4618c090f7e30f422c810b22e211a412290529187042c2ce832f0ede443443d8309170648dc19c884111c6230a5c1c2450b39230e0b988c296ef13d47c94b6f8b3a2d4c5bb8c1b0c1248dc085831106120ce442088e31d921df22cecac30b3a2e4410688411032238c189810b16de2d32412c10b22e117a63b985e882ff0c440bf86ed051116765618b830b3a2d4c55587d9904a2cb2071c7d901c52e0e5618309041a19be42088e3021619ba5b0c705201d1f162f7875e8cdf0c44125817320f116762ce8b910cde094c196876f0612087c19c88411032238c189810b1e4a0c0c36481d30ef6142c0ab80af169a2304555466f97062e442ce83090672210440c88e30cde0c4c08587c51f8a2dbc5b08b8d0c1e14843bc81570d9202bc5b9d1e720352dbe1848aab23fa183c88590168cdf)) (q (ReplayFast.packedGroup 6 0x40608081aea4b714ac2938b4aa49714ac51e523b8b8e15c291acb4909a62cfa918c4a1093e1bdc027836e9cbf105472f428f851e0db2824cdc72092379a917c59307b1489e18a878ca3a3474429e4f759eea2242908c52b1f3d474e17b82ef0511461e29583230ff545f629f917187f20b7a00bc025002e03122c0c2570b01419e0af9066a2a7148c3c651318646125a384c3130e1144360be8056a1db0ed484f50db8c5a286a102c2052035407e80f90a9073a4302833c1630415418680f8dc720930e6c6e7501f87520ed48484e0f861248ea025c04b1ddd06be23c8e0e823f06bc08f4db58a1e14345374273862a1db4291830304e61e325f5c12d1b692ec65d88a2091e714442868bea854f23cc1534feb864630ea7c9d1410ef53d1e45681cc851f01541474ecd967a134c5a34ecb862a438c3c6466f8a56474a12ac25505fe095c8c34105862619bc145828902be0412763c7bd1dda148c2844a6782be299a739c15f1ce53b0e1b780190ae1383e12a8e0e9d3315548984e978dee0a2274ac5110a1e29da067c0150026033a73fc19d091d39ce0b081c69cd742e486883a91bb50dae2c9836a9cbf164c917472f865a1cbc951410f821e015a270c76f04a6138272bc5270a750a3e188804f00a60a3a718c5950519387e288850f16492f86288850f17c136fe3648c3b8612492c8854c1f88a22a8a5dbcbe909b22f525d8c835147528467ec8a9e929f3f5414c8f46917f16b41c7482f8642083492a8ab08df31444287850d183d1aee14586bb248a1be23fec8690a7d12d629384b48f433a5c6df80d91c3d1de636d92688eb7146c93946bf86462d4a103d035040e4072302c5910c79103e28d88b30f111036094819905750ab62c485910eb508967e1830284034a5435f41a18b321bea00dc01b169d02a628e90da805b02a4156401b917e0804207832f21da103481a86e50db206843d486630cca48847598029003600b492d41a1881a40d436c86e5203a22fc83c840f065e090410087250e421d243a38605013a073c8a981a122ce457c11241a1a06a1d1c3a48725203a0c6c83c81cf03a2454c13c81a1044918162338a111e9a411c80f903920920e945db8bd305862e7a206c40d04020b748979298881b22fc390871b081e0cbc10090ed0ede07b416e8b4d253247ac04e85f503a2454c2068599244245f2206c201244e18142068317176245c2302c20120c20b742078191046e0344835929d002a00a433a929720ce180e2ca8182881f080491a440d85ba49ea112c7210e360cbc3b790790819080645f8201065e091461d81ed081e1ea432282250c062aac58086fd246e0ce45a688450fae2d44596860f2421180e197876f063640d437286d9223e0c0c94a9220881f080410988bf065e090461d82450e0a1dbc0f6871b0e42253c2068aed05ba180c5a68aab16021bf491b83391082238c9418b51058622344178b2d0c1e103c59c811b088e42240868e5f1fd61ff2301c8bf0e4217d40d581b703863d342338a112022000c85f8de521ae00dc93e440d8636148c81a86e5223e236439f92d101de009400b8778855f3af47398e94840348c410082dd1876035474e8ecd0ec206ac73f829b15d9080645f8c3b049a0c5c0f682dd04021dbc39087a10f46465474c86050c0617a415780f125a2084407f928a840322fc10087a9236a48c42068eca840348c461d82dd15da080406a8e571cfe06ac0d4819f115a3b0c6cc8e6b23663ad25d8c2dd027e04343b1928d0399080661d824d117e1c6c39082010e461c1416e81ed062e046c770813302722ec48b885491d9638c42fa846914223afa718c1cd1d8607ec0fe86751c6139ce14d8e7284030b7418b92d3206a407431082011d661d1c0fe813f1dc60732100c3170a46080480e4c3b917e1c9432182d318760cb411592b102ca0bc44a792709877093418b88bf2462190c0fc8725256e45c47c984651d7d2f2628e849e97632f245f78c3b06122ec2157c15303e6142407992d081e30abc0784e319bee38c406c8ec6a10b443474e47fd9fc641dc8428ef90ffa420a5d8cbef17620c7c41752d58bd24652969c6330dca1e1a94fc1c9253e071a078c0f125a31b0c12f52898a62033494452cf8a361272966c5910e014b2e1338f8e9e570494795484990923a42964c6ef1de94b1e18b9170a58b04cc0ab4bb3828a0f5208bc51d062e02fc08b42018402055a5d5c2191fb922fe45f8b52881f09141158229034e06ac0d4908b1d3a42146e0867901b219d48408e21081e422245fcb01175622fc5a64b67860a0c1c5b348bf8646407430488bf16592eae58081ed258a2ecc1848baaa58b2c045a68305258743d459652c18402093295fc3090ef94ade1698133256e1d8295ec71d08ee131a95dc71d0e4e3e8a360c5c30d8147be58f8aab03aa47bc59642ed83aa0c2c17652b98c5e483a944c653251130a62f0876083d72064176826503d5098e307830f11c6098c274877c84c70754187876710320bb41318c28a56f06ac15d51bd863246f235fc6bf24414ad618c86d90f1143b6013802121d94ace18c83029ccf048c2818e66a5630b4c15b482f858620ba733c519083e399c20e52af82ee0722956c2dd0be2073a955c0270042033a954c72320151c4e44487129ccf0d742334325864a399a953c7352015) (q (ReplayFast.packedGroup 6 0x15c47618d8902be0584203821119d6340c1218d8503ce08644b14011872a003c008800f072a16dc8d5403d801e3c7c3a5803d1cf6384a01ecf1f0e9602241ca800f0ffe38043a38e3318fe0a64008803100aa380c7084011802217ac3a385b722ea0dbc20283fb1e6e422a008c4bf1d89003e78f874b001e070c70d800f03861d2c7ad8fdd001e06f40e1874b002200f47c74011801e070c3a58747011200448368e0305324712008c1bd03861a0a007c74b0e8e022478f8f9b001e02e4019801108c62042008c00f0e963c7c05c87470bd602242f88f5b0142017c051801105261c9471b9199030e16b4109866d2199028e01980a100be3e6c1ca91751e92014c77c80e304d2161478a88091016232c7e9808701b2028c109818b1bea152c35990c68147028c1d380cf1d69028e0678ec08023003c3a58f1f01721d1c04485f11eb6028405b84051f3611fc07e80f70066017c0ae8f55036e3be413485851e2a380c4018809052a0a5c14c86a711960b2436986d50ece0c242a886b7067220fc07580110296028c40740fd88fe00cc3a587471f36022487f80e304d6130c2a1854b0daa233c3ea80fc898700cc02f8e5b0316084c40383a71ece130c04380d90a923ad2403c0331eda130c04380d90a923b02261c0330fbe118e8a680fd9e2a3be40db8f5481c73c3c1d38f06817338b41d38e24816f0e5423140a1a02a0e9c801400f8e961d1c7cd85eb011217c47ad8f1f072a37c46c98db11bb236e40db8ef904d2161401e8e4902e20a4c14c8803100e20246d288f92296451c35388cb1bea0b24231803d07ce101c6fb81e7001e028405c400f880e37dc0f383fb07ce084c63484351b32003c6ce805322ea3cdc2618548801f00f424480fd0da6003c10680e3016d39267248e369eb706c40d58f5a9f3743946fc83a7219d3d6e6dc8f55a08a0e9c82f4f139e263d5486383a321ad3d561d383b9217d3c4e6f88de5073e376277ccdad1f8e0e9c7d94499893242fc84e83ab218d3a7613382691e251f9682f87e5208937061d9905e910342741d990c690ff21fc6e58df10756379243fc87f07720ecc853487fa1620ebc86b485d806e380a3f3c7e71be20e7485847e787320e9c6e547e5873240da24cc49921620e5c86b449986ea0e7c9734495a5ae3f1a1e7c299110105be6ff9044811302241ca84990e9e1d1c3a5908d210617ac0b7805300aa013c0248ef91f36370488883a7101641f47e987ff092a3d6c7aa416fa5da37041dc83a7210241f476d91511cca388424a90891d3a00cc02d80870fbe45340b7911881131d3c3a580891b824bac3a5874f093202246e08dff20fa17ac8418747211a0f3c83b81b11fc616cc43f40898e961d3c3f38e21000e1d2c3a790830fca3d54044907d095a12643a3908d0bd61f8477984dd0bea41da3f3c74b0e9e420c3f28f55011241f42568747211a409c0d58fe31d5a2174779918d029a3be2044c74b0e9e12642db83c30112125478f908101ba0a4474e44958106388484280df1cca4202044c74b0e9e126404187e51eaa43f478b83e700ba17ac24a90811db645447328e2121123a7401980a101121f7c3f380b703ce44667cd81b7204d12563a585b70e8e1d3c2f584990fca0f0c04190fd1e2e10d488c91751a5a125420092dd1e6d125624c85eb07861d2c3a3874f01061f9487e91750b6e3c5c88c84950a3234b48c1841125bb12fc7a651838bd616dc20e8ec522660f7c38e8eb2a233020c87e91750a32422e87f8f4ca0ef11fc244917500a63be23f2c4990e9e1d2c3f2907d07861ffa3f2c74b0e9e41dc3f28fe2a0ef1d3c3a581ab204d1f9624c874f0e961f943ef87dd229a23e4738865520ee388478f90811d06108c74e908b00ea2fd481350778e9e1d2c813874b0e9e3ab42548e371bea0a4c10985491d3a38e48459183036e42240b78f9a90af00cc88c47e580c245940998ef889331d3c3a587e5204d09961858265084612623f2c74b0e9e41dc8418747211a4bbc6e080b510ae1f9401c92dd0356227c7f152ef8e961d3c976c1c3204d3ab62d98eaca5d704e47aa52dd8e9e1d2c83b90830b6e0e5496e52e9a0fa0e6483b52e7a14e0e6485f52e5a0ee42dc7d28f591fe60a6413482c4a5c71b542a58e5a9d573aac0b852e1a0f641c41d98dbaa26b01cc89a52df8a2a1b3c61d4fdf864614bc7ef8e0ea5bb0e641d98dc119ba41f26d4d00307323fca6d3cda7073236a25fbcbf714ca11245394bf788ae11445fb51d18a56474296dc5190939297622a845b14b94b6600190df04d2420296bcfb307323e9272ac3050c1e3952969c52b06120c8c29e88911126226c87d88e30fb63e7c3bd83370e0a1b24160875e9deb094c1668ef49f070c243078f8324a94ade3749226a547110c324833d0cfe1f5c44a529d865e1ea294cc61f1db14a5e31886f10f1921d644686cf10e91136228844ca52b0b748f54fed8a3a3fb25bec2d116f947e637791f8a27700dc89d528d86324b4a795c2d11e5548360f0920c90570ca441550eb862643aa888c041222111ee12e847aa51700dc00151df8a46477a3f9c3090fe545562889154a507134c58d4f758a563dd429d527b9b8e0eb46f352739e3a0a1a938c30f0ef545e60969178a4d31d0c3af417d95c23a44584410f82fa043a8adc2db22b506be26b84d913d9) (ReplayFast.packedGroup 6 0x2340ff8c7d006a362c0fd9013196500462cf81b91b3e08ec0db82ff05f60ad43b785c900c60a646248cc71982332c1d485ab1906085c39e8215114a22ac47c8e711fa637d47a284230c9a330c0088cbf00aa001c63680a503f6102406240118752004210bc5010a0a1322031c5010a0a13242cf919911f2229440986a70aaa06dc0dc87730eda1dbc39e84d100c6084c12282490c76085c2618c5f18c631842a1c5750cea173a10bc59f0372085c62f904b18c1085e2aa859f11ca085c16244d18b3e06e46a684d103fe355c3a28d5289a3315424ac3bd1a95018e3b7873d0b3e466447c88a5102a217c7e988130d4e2da42aa81b7037208540318673049612542618c5f074a0a5a261c1b907520b1407e82611c1512560dc85d718be0b14046821784c200c40c142159892331c1d481ff19a21d1466640638ede08541ca806311ae3ab42968217170a130c5c44217872a1dbc10b8bcb0c9a35ba10bc65318c635e48b185d720960b1c22391ce842b1dbc3b684d1042a318c6bc83a91ff60b1c5dd8fdf177908563b78219042a085c2a18bc7092a2ef22a1c64b0f2e2efa268cb7f1702125625682979ad60ea462e423b85fe0bec15a81b90a0214140af81cf0b1e0a5c24a85e10bba16d42dc84d10476319c6958d01199e35548c48d7284770bec17f82b51a0a342418082fb04761dbc2a18cb919fa0a742598b87178e192c5e1454399760a6c2598bc4898719246b7449582be0bfc17d82b50372073c2c782970ee61dc40b784950ae112666778cbd1a3a223c695449586960bfc17d82b5080a12542fa84c318a233bc65e8d211a3a126468d44c38a0214141a584d1098632e46798cf71a0212ac14e899089870d2c20284c3199e331475c8cc089870a644cd44998072461224ac5010a0a0d2c26882ff05f60ad43b78989136a26fc3878d2b1a020a646674405859231746a5839d1a750b261648c53074e34ba164c3990766315214bc7730ee214043b785b721ee1d0a0dcc1b5052e0e5416481b91cc61012231c4631a760eb46ac4405880a34221fdcd21074a34720dcc13905920a5c0dc81b5034606f424a85010a0a13440a582ff05f60ad41ca83fb080a352c7a48d1d19e633046aa8299095e0e3c5e28ca509361d7a24ac139052e0e5428085051ec1118e1d883b71a6910161d28d0c87f70fec1cd83a51a750fee6a583b11a5d0b260da81bd1a1d0a5e0de81b51a1e0a5c0dc81b503460b221adc5c3098a1d0a1abcd1d00da33ba164cced11f234141f6813919750a5e0dc81b5034606f40af88a51a1e33b468282971a2e34342d381ff1a2a1dcc0df8d070bae412c44b8d110b7a0f3468986791a150a5e2d385d70ba6412c2bc8d111a0e05bc1e68d0d1a163ae40f3c6791a1216fc689416f8ee61dc40af83490b3615c20a5c5a50b4e33ca07ecd4d1a7a0e7462f40f9889e18348aa40eb8af20e6c7a040e3890a160c36a40cf8b4e174a05cc5a71001028e1fc925e8143192c24b403d861e183c8aa400d81d2010407c87f5001a23e4405889902e1004601c85a51fae3cea007c0890e9e1d1c3a583950be2003c008803d014206f40d890111fe6406480a8f810b0612140228f15101621541ad83e708d102863a5800f016e00f405080a3035640541d98db0816f1f9c4408dd881471d2c1ca800f007a02846e0900d1b6102867f981ab206d00f63a587470112003c1ca803d216e40dc0e181b70fce372c7d2909d006e1ffc70182991eb100f63a587470112003c01e839507660e6405087ff1bb2070c3f240a18e961d1c044800f007a0ecc05180a1037a06dc6dc40a38e961d1c044800f0e9e004401e83990766433c86f91351bf102863a587470112003c01e8399090a028424a8f6704d202da050c74b0e8e0224007803d090a0ecc0508269016e36940e18f5281431d2c1ca85b719ba36b201ec3952162439401e87e71be2431c01c87ff1eda0a646e08e03036e3f1a01ec1c320bd00461ca843510fe12640de81c303620f243ff84a90022417c1d590b71f4a4b947ac8831053201a406b83571c0500467f983ab2029003e3a5800f0022028401e9014814302841cf80a31e2606c480140a39bfe0ee473d8db08143404401ec1b11cf63c4a008c00f072a02242f5874f0e8e1d2c0088f13009206f48ba803d25b2437c23f80b702723daa01ec74b001e004478981c320be003c3a580111e26070c1cf816e80231d2c3a3800f002202e401e83950ffe028c04485eb0b6e033c7e3815f1e92220c23f80b704d6028478740cf8e961d1c0078011017200f41ca87ff014602242f585b7019e0ee4001815f1e92220c23f80b704d63c34050cf4d06920282067c0111bfe1d2c3a3800f017200f41ca87ff01460d2404485eb0b6e36b40af8f49110611fc05b826b1b3a3d34050c71d097e02842b840b785320b1441880b711f2226205cd0e521be0ee46ff8df8807b02243a5800f072a1ffc05182990bd609a42c2803d22ea11fc16280b7906620c446388f925c5028e7b58f6d077237fc6d240a187be3cda01ec0311c0500460078349072a02242f5874f0e8e16dc3a582f50ee21dcc6ba8d8d1ad215c41dc839f02be05849298c691aae33ac68183c90ffe09a43958cd1053225d2007c3490be20e542f585b70e963c7c0078e65007a004417d82f50ee20c043b98c972352)))) (q (q (ReplayFast.packedGroup 6 0x1c0488c6f1db633d406e8ed1190d0dc60b7859f1a0235cc1de904b11563f4c210800719660b1463e423b8aea018c0dc85cb039e035c0b7859f002233cc10b8d550b7a354411d88a5115623e47e9876b191e01d46a583bd0842001c6528c75058b07ec46e423b892a464210bcff52065035e0b783510ce603ac06b8cf31a9e017c2ba86751aa216f410b8d5481af05bc2cd83490ee6141c28084fb02be1b042df80d71b0e19d403d40d782de16fc1a880d71b0233f42ba805f042f1c441de821681af166c1a886750cf2130c6af90331db6205463c8fd3006635b4043c3bd113d018e00881b918a233bc0318d1b02de035c68e85b90b7e073c6918d27047605bc2df8d270b72348c03e80550692057c04388a5115623e47e9876b191634841de8421194203b401780a506e1021e0b785b91a46021c26040d7858a035c69142c580c6346c0b7859f03723144677805f0022172c1d481cf058a0dfc68f84c1114a22ac47c8e711fa6062c7418213191601d4778885718e513068c88d2501d61a7c696437f87521dcc3b6837f232234940fe86a124b10dfe1d4805f0ede229445588f91fa6062c10982231a4e16ac64580751de20dc60038c72858b167c3b7867301d6349433a867b1a4e347c82588a511f20dfc0c5406380c6347406b8d23037246dc62840d7836e3412031c7730ee2057c1a580631a46163c93a406399de057c00881b918a2017c0318d2b0b620d2c2e583b5039e035c2df8d2709823cec11dc6730cea03ac69240d78af216c40dc8c5100720d0402f815d0ee61dc43b7815f0ae216542cc8d251a52035c35a88a7114a23448a188f90bf6153c0c58d271a3e084c34a866880c70d2c3b985070ee2140427d876f0ffe13142e186c1072a1d0c39c85730bd60a4c0c68d22802306e411d81b7002231446778d23197a017c2d380631a560b141b88d1b093312642bc85d28983017c24cc8ab1fa60af21b8c1b918a206dc69182c50b4e1dcc283850109f6057c1a4859b0d8234741b888a51ce226b469043718a02057c1a484fb0ee6141c2cd86c11a3a06e462881b71a460b142d384991a520dc40fe904b1a49126645c8d2086e314040af834909f61dcc283859b0d8234748098ca1006a461469042c5876a0ea468d8d1d0b8605ba031c1b900223144677805f197a08ec0db8d231ff2205447c8fd3114a018c04391af1a52404c8b28ca081af15e41da85d280c708ec0db80111a4606e4628824b03fa34940318087877a3482031c57519de32f47fc88f9114a1c142d384990ba2130433a8d26806300cc2ba910e802308ec0db81b90022018c0188cf9198e017c2d89033102a3f4c06b8d3d007202341ca80fd11b6098416280872012060c6bd8555114612a47a642c5802601446558371071d035e0db8cf9206620547e984d1010f06dc67c805f03f6091463b8033010e036406a8c92806308ec008806300620b14075854519f615d433a80d7077a33da2a2c2c501d6168c031805f2066205447c8fd3114a150c46d82610a8a0af469f454581d6382c0fd8c79000e0ef46b642c58b46018c339824b058a175c2e783bb076a0ea42ba84c309a234d43548d4689a3151470544c399ea33c4679919f19f50b1645288a9115623e43538fd3206632e402e829d058a0af41308e0b19e100c6008823b00c600c42618cfd0d26340a261c4d100be23c41de83b50985151613088da8063134407585450aea00c467d45458b46173c45288f901ae40cc2a28cfc81af168c2e780d700be1c4206bc8ab1fa6229406b8cb9053a3fec2578cf689a3168c33980eb006233ec65c8cfd0aea15142e988a51ce201ac2684545875213462608cf281d71dcc3b680ea8063017c73e88f9114a20547e985a311b609842688711011a001c82585730062060c0fe81fb18f1134602f8e7d102a3f4c15e83bd09870ea410b44c18ee61dbc8d842179a9634ec6b785bf02dd018e0db81b918be31346248063042e07fc63185bf18aa223c1d28c5c842f3fe447c88a51026222414d85a70372173c2a28717095e31720ffc7730eda19cc33a8c6101d707f492c40639ff223e445285a703721dcc3b8876f02be05bc629857901d6173c62a8673069615c42ca8c610cea199c6314011847606dc0dc801100c6317c6268c4918ce169c1f685c311f205bc4528c531c963172031c34b0ee6141c28084fb02be018c67c8cb91a0201742e186c102de16646788cff057a33dc10b87de80c7017c0ff859f0b8635f466783ed102a23e47e988a500c60ef46b942bd876a13020ffc05f06961dcc3b8815f02de15c42b9859903fe0af42d3805f234e174c65f8ccd198a085c45342bd83fe34f46bd8039011a1f7c6b58217a28602d20ffc1ff1a7a08561d98d6a83ff0ef41da8d3a802308ec0db82ff05f60ad40dc801102de10146cf821703fe317c62682bd18a507fe10b821503fd085e3b8876f198e333c6608cbf02961d0c2548381207e03aa10ac299042a15341f68d4c842b1dc43b78813102a2da47e98ffb011a12a401c87431a8907fe67c8cf3236e33c2008c1b91b3e08ec0db859f002233e46268cb919e60ea40ff82150fb907fe1d48007011a31bc01a81fb193a404c67f81ff114a085673889ad19ed00462cf81b91b3e08ec0db80110b7a35f46338ccf1aaa0ea41f6881511f23f4c4528063800e) (ReplayFast.packedGroup 6 0x40cc35a8873179a2dac3058552812301ec01880dd02de33e40dc8d4d01fa02440a5c7710ede1ce439d84a90526021a06ec043006201ec67c805f0372073c008876f0b3e158c2aa80910b8616f46a68d7901ba1cf41499199102a3f4c0a58c77000e06261d38d6a829735e46a681b90296324c2d58395074603f41bd8d5a829701340af8075014a0a0c01740dd895235ac1d38e050b5600e40198035192634f463b8cab00ea0b12048c03100f633e40dc81cf00c60bec3b782ff056e35f414d8091049235fc3498d79179e2e1c3298bc081231db43b787bb1afd01ee021850105f60bfc282815f036e163c01f807b0bc217742db85e3056e037426380910ede2ee46078c010e1e363a0a4cfef17a903760af858f007e34241d38d7501231db43b787b880f7057c2c7803f036e010c031801103721dcc3b8816f0ae201ec6978039080a1dc43b780dd01221d2c6ab40dd99e6355406bd033102a027e7e9889e80f7140417d876f05fe141403d839d013e0adc68b80d70bea26fc4c4870f098e26d206bc76f01ae287c28085050e1e131c50340d785fe0bec15b899a813f01ec1ce84fb0a0a027c3a587470bea12744d98d75090a363204fc7710ede024639c812d0e75021e7988eac80f71dc43b78cf10b6601ec6a280870e721cec2548293080a38dc827916c810f1d2c6a3407b99e240cc40a885f056234ea021c0310372317c0db8c4e807f1dcc3b8834b24e900c6031801103720bec17f85cb039e01ec0188c4d18a6169c2bc803f18aa010c0008065188a08cc15b8c670536021c06785cf072a07fc1e58c62810f06e463385790b4e1dc43b688a7114a450c47c85f90312084c2a484a90e2e317435a83b10f9231941ac8c470b32085a021c1b9007e31542d387710ede010c45288f91cfa4664633829306b5010e0dc8042807f06e401f8043837e317201fc579073601b43888c670682169c0ae8c3f02361d943b788a7114a22ac8a188f91ce2062c8cc83811e8a084c1498295095214b48218c630b5610a43288c4511a201d477889b108de310c04f803f0fa20d6473b8513239a22140a480430d7100c603d81b90b96073c0318011006246dc1d480610b4a33c40438d4501ae02442eb40d7875201842d2876f114a23e4738818b23320e0410982930952410c6a085ab0a923232043d0331d3e035a018c07b0372172c0e780630022057c0188cf100be021c81988f9114a035c1de8d3a81af169c4788091a09619cc0758d3e810f34bc3b8876f1a8a024426285c30ffe15cc3a1839505260632018c063002215e41da803101ba021c8a188a70ba6033c0a582331a01021e0318031076a15e406b8fd31156033c04340d780c600c406b808681bb0ed42bc85a30ba6229c452914311f240cc043ccff016a33da018c3b50af200e43b987710eda166404385a30ba6229c45288ab228623e47e987f71cee40cc23f83e70e0205e40b9864119f600c40468c6f00b63bbc64340878b320ed42bc87730a0e1dc428084fb02be021c1a585710d82167c2e988ab1fa6037210bc47f050a1c02043c3b50af200e467980cf11563f4c0438d4a81bb340406bc05f057902463b985070a0213ec6a28d2f06961b0203ed16f0fed01ee03181b90b96073c03d807d042e035c1d480dd012200cc1b885750aee360c11d889e86e300cc46f421781ae126c10b40918372172c0e7809102de1db42ba857718f6360c0fd84151d31024603181b90b96073c03d807d01ae03741d4806106ea05bc2cf80110eda1dbc388818d019e0a4c45288ab11f239c47e9818b070219540488213019a12a41bf873d0ec60dc412587be86e30dc4126437f8b9231f464a807517e90dc670583750b9606e435483d702263d2206ec3a900c205bc67b80dd006631bc0fd8e0b202633fc2bb88b9114a39c41588d010b7a33f471c8393190e33d4204804a81bb037446f81fd0aee404c67f40d78752018406b8c9d006a459406e823b9fa603ac45582238ce6175a06bc3a900c20dd40b7859f0b9606e43b7822307ae035c46f808d11ca15d43ee8fd3042639c445586550bae19cc326866d0475035e1d4803501ae32a465387411d7232b465985750b7a46b46574223875205bc2cf8055044600d406b8ca903f6102475c8eef196632042de85ab195d088e1d480610ede237c04688e50aea1f747e98e71115619542eb864d042619cc111823b81d6360210bc3a906ea05bc2cf859b00aa172c0dc87710eda0dcc7a4870107ae11740b982850812101c06b80dd1e46239206eccfb0aea237a06bc033006a31aa03ec07b0372172c0e780630022313403681b902de167c62e83a51d72319c2de8c6303fe16ac2eb8c45114a23e47388e370316208c1c0407b82de167c2cd83490372172c0e780630ee6141c28082fb09f61dbc17f815f00f6313462a86c10b7e0adc6338c63053607fc634807d01d62f2c6308543114a23e40c48653177d01f60b7859f0372092c34f8e0b18c209842a18e69115101ee0dc85cb039e01f403d8d4f01d61a7c6ab407b80fa018c0dc85cb039e035c2cd83490ee6141c28084fb02be1b0403d81fd01d6382c34f82611a06236c6c7407b99f601ec6b6805f077a23c203ec0630372172c0e780d7002208ec0b785010b36057c1a484fb0ee6141c360807d0aea167c1b882170b9e33dc45583bd1fa6)) (q (ReplayFast.packedGroup 6 0xe641d88dd10bee121416e91791b76263c4d3834b07320ec46e883490586003c6eb86b50536038c6d781a51b4d06be0d789ff09aa27c21c9ced5016d0dfe09984c886f72714500860d141108ee299823a86e30e541a48dc708ce08521adc01b122d0d666e183b11ba10d563248dea858b0d2c1a482c51b8e373c1cb8dda858b0d2c1a482c507460ebc84842c586960d2484f839d2171028e051853e857b441c78a42b392fe26648e9825325610a5610a834b0692423c1d890bb038640e210ac21506960d2414a42b1876a37f214ac2951b860e7c6e2429587560e646e6421587660852142c2cd17d509f6449853e84f7091c721423b86960d3c8c542338a32499a111c34b069217d404e83d4842f219c1f8421586960d241dc83a7211d07fe10c897083ef1d5437d41e78aaa157c31e41bf801e17da071c585008a3aac07141bb80ba159a0dcc57b0ba1068623892231e71062672f870b02ad061e37a8ef482df0c3c30785110ef905ae022835882bb170c44b4131895a334207ec9ad197903b62808505098e31346338c5518ba0a6c2558bb481d7114461140df899e354206ec6a900d5029635487be80234034008406780ce10947a2409189563a943c1407b8d2a018a03ac7710ede1714154873a80d71db43b787be80c71dcc3b7822b23f9010e0218c551a920ee46a540438086315c1cf8c5c80870e8c1d38d5880673a3462b83a91a9100c61db839f1a9900463b9876f0b7e00c434a8666800b00140088395201a01d2008c03300d600440218005033e06940af85c700aa16542cc8d0f00f6018c688407b807234542eb8d0d03ee229a031c7730ede19cc33a86671a2500460088033000a067c0af806280eb00cc035c005033e3422031c59b1a1201563b98771069648ea021c005033e06e46274033800a067c0dc8033189d00d628892d2806700140cf81a51a1e00140cf87730ee216941d480330692166c75380352096175c33980430ee61db468891a31a15010e33c8d12806b0014019816f0b8a065c0c987730ee2166c1a48ea7075216940cf88a51ce245b42548d171a2601ac71c8cbb0a923222019d1b7002300140cf8d06800f1dc43b785c505661d0a002c011036633b40dc8005002206cc627400580aa001447c88a5000e00440d980430752341c01a803280870154003800511f2229440a8fd3002206cc021803380663452021c59b0ee21db413e87010342126c3a9807b1ae9001e00288f9114a20547e98811228601542d380110366010c031800700e901ee2108cb480eb05bc03d80748087010c031c0631a0e343405a8d1480c71dc43b6827d0b321c040d0847f0ea6351c2bc83b50fed010e21a8043000e018a021c0070b4e024402183c11a1102468cd83950ba5010e2cd830105ea13ec2828f4906f61284107804280f715dc68a40759a160eec0f385d0800b015400881b3000a0ef468640638aea15dc6c18d65233e354a01ac0390069001600881b300aa00142d3805f0932341a01ac5790ee21db413e85990e0211fc1ac912b019d001602a8011037606cc3b985070ee2140427d876d02be0d242cd8005006a1b0468b91af1a2a09f40d087531a3100d6002816f14c2084c3b8876d1a1200cc68a827d0342001c3a480630b9100ce45c8d0c800f166c3b8876d04fa1c0424d8c9f08423432002c16f114a39c40028d130b7e16f46848d1705623432002ca6104261dac64480071a1619e4002400791563f4c45285a70066001c63840339ce2166c76d80a51a1a34244d689b100ea32ea002c8ab1fa6229c457859b0692017c2d3815d0ee6141c28084fb02be01ec70581e30122022c0028033006a31c464f82791a2215d42fd83930c2e234468483e70d821c2c68b86b51a29024606f8c7104f20294688857507262334684407b84f6459464f40638ede3f4c45582230cd9015600881bb0366343a021c27b1c1500c63b9830105f61dbc2df83cb047219c2008c1b90022018c018804300f6073c67c809101ba35f407e8055026203b40758caa826335f481988151fa6092c0fd8c77006604c47a4876f0ebe151c3b04131872a227a07ec0dd1a7a00e46be9033102a3f4c02f8215011903b6809875e81d7228446d8d7b04c2402206ec50101ba057c27d87730a0e03ac69e83490d8235340c480eb1a7a05bc2de8d790a0203740af84fb0ee6141c1a486c11a9a1c9c8f280fd0b56324c03a80ed026103f66b585ab192632ac01a85d524f903ae06e81b906a200e407e80eb1ad6227c3ef9143037e35dc2bf818702d6404c65541bf8ee61db40fe864120260f9c1aa8caa81d706e41a880fd007203743b9850709f61db40df8d7703fa03ac344864104921a846bc8d5b083239d476b8c9281fb0e543ff80fc837f35ec2c180dd05ea0bfc0c390dd0c1235ec1a8850709f614140c18051009a32ac2528c77083e09ac24683ef1751061e01c805f03f631dc1f7916f1ced037602f81b90ee21dbc2aa85990b3634f401c81871a9a03f42d980dd23320a4c3a184a91c0a35aa0c3cd3d00be1dcc3b8876f0ffe13141ca8743052603748cc81870b5a084c6bc86690d264a5206ec0391ebd024603d80430062018c00887730ee21dbc0af80dd02de34f41a08091069615c42b985950b3205dc6bb8d7b037e131439c41bf99f2057417d876d05fe0adc6be85b10536) (q (ReplayFast.packedGroup 6 0x2dc1ca85630ab60d2c1a48029211e071483881b50bee3b540de81b10e9642640df8fe5213609a414d82b308aa25f41aa8994836b0d2407d834b016e06bc0118029038a41c43459097036204e409f8fe51eae3bec0d288be81f7008c1cc83ab052a03ec0d7802307620e641ca834b207a1a8c23340fb80460eac1d88399035e02dc1ca834b038603ec85d41af816e051401181a1035e008c05b834b069206d484e83b1027204fc8648f671e0e06f40d892d71b52099c1e78e5c836b0d2c1a48399074a42cc09c813f03623d64780913d1b5106be1a5834925d1069601184a906920d3c5e481ae8343008c25480b706920d3c0d7813f1791034e011834b0692285450384d9034227da014c34b069200a484983b7211d00a61d2839f2141008e05b8349036a008c0d281c30429008e05b8023038a06c40e181b520423f54014880311f238dc09c894e80530d2405b8023038640b40de8f89008a08ec82b857f038a4084014855b0ada397478a81711dd6416c130901d021a1c02014c0b7004607140d881bd038606d41ca85630ab60d243518ed50bee1d2c81690211f123f5482d905d008a01b415e8e7c80470b1401180290d524152014d0e1004706d41cd8349016e0b140118ea1205a06a434a82491fd242ac21581fe80470b1401181b5069200a40698249046600a401180d30492415211dc23b058a1a8434c9054858b0e54233423b836a0e541a4839b205a1a8423341b5869602dc0da8ff7035240ea0dac34b016e06d40a2907a836b0d2c0da8fa9016e40ec0e190c1027204fc7ae8f0507da441c72741b5869602dc0da903a84670e6c8164215a08e0e5c81641bf86960d247698002834b069484f839b21a106961d08397215102de1a4834b067e0d6410a837106920d2c19f83590ab6158c1ca85f7047608cc1e58ed50e9606943c781bf035602dc19f834b069240b41ce903a837f02dc19f834b06920b1486290c31fee1ad4819829b0b6206fa162c39d215e42b47f485af0d6a40cc14d81bf8e26204a0d2c34906960cfc1ac855b0ac60e542fb83cb034a0b143df41a586920d2c19f83590ab6158c1ca85f707961d2c76a823b046606fc05b87bf0eea0de40d2839d218a430c35a83931f5206dc81d41a5816e0d241a5833f06b2085421a9091215e42b435a83931f4206941ad8fe904d60a6c451898f0a4e12c428687d3044e12421c9c0371e2a1614134880911961b421bcc34906960cfc1ac855b0ac60e542fb83cb0e963b5411d8233016e0a4c1bc90ad072621747d04393869242b40d282bb06b609ac0998efe86f30a4c1a4834b067e0d642ad8563072a17dc1e5874b1daa08ec11980b700720e7486290c31c063ea40d282bb1fee22840998f0486b742bc46d8fe88477156c1a4834b067e0d642b18395084906fe2ad834906960cfc1ac8563072a17dc0df8421046702dc19f834b069241ec1ce9074837f02dc1a4834b067e0d641ca856304660e740df90af047606ac0db8fe91f4240cc01b8811229a3c548568ed506b508ee05b833f04660e741a4902c837f0cfc2ad856306920d2c1ac8395037d08ce2ad834906960cfc1ac8563072a17dc007834906960cfc1ac8563072a02dc1198393218508ce1a580b7218a0cfc1a4909100720d6481d81ab036e3fdc7d482bd206502de1a4834b067e0d641ca85690ac6156c1d383b307de17dc21492e1016e003c76a909b2132117c11d81af058a08cc31c8379212908ee2b4856306960d2411d89dd0cce425a22fc6b507660e9c1a5834909ae13644518fe5034a3e7401b85851e2a09a48e5442986920d2c19f8359072a156c2b183ef084b17dc210c757016d0fbe1a4834b067e08541ac83718d4602da1acd01f074e0ef41d99092867f085419f83cb0d460d641b843cb86920d2c05b437b8a6614221acc34b06920d641cc83a51b910b16373837a842b0854162437186960d24824433f872a158c1a58349067e0dc483083931bcd0dc619f837106920d2c1ca856307320ec41c98dd086f315a42b1855b0ada28344e4860d142d0cfe1b885690ac6156c1a5856d067e12a41bc839909ae06bc506823306f6272431c8a170c1a374a1bcc34b1b9e0cfc1bc8377079608cc4e943cb872a117c162437b86920d3c967437986920d2c05b8ded06e212346cd83950ab6158c1a4834b20c2379c2fb833f0e9637bc1a58dcf096604cc6d14355a3a623d219fc37106920d2c1ca85630ab60f2c8308dcf1bda379c2c185f706f60fbc4ff89ed09020d544eb852906f21e3c4ff850d11f60b1421a8349069641846f38c5918b60cfc05b800f0fa61ec46f78891112626a450486b50e0620ec47183090bfa1df21aaca0b140215a42b189d70cce0d521f7c37b0ac60f2c1a582c5086a37b46e78c5918b60dc42b4834f07de37bc26385250a66199c6f589dd0842274c4f9864913f5108635a85af0b061204245842113c610a442987d288430cfc21088ff0e06191c4f444218c9225021f7c3cb06920d2c8308de7072a156c2b181be86f7156c2b1839507960d241a590611bce17dc2b4834f0466127427a851b0c7237a41f7837a87970dc42b4855b06960d241a78399079606bc119849d0a3618e41bd8dd28797156c2b1839506960dc41cc83b11ba217dc6ea8349069e0f2c24e84f507df003c26343cb8ab6158c1ca834b06e2) (ReplayFast.packedGroup 6 0x165c1438cab0ae21c0413385c508fe35f40488d6a80631db43b780a5006500360028ce1019e348c03682f505fe03746ad813f02720a1c6558cc704ce00c4806800c806335ac66385010a0a00c46a684c9095a2e72006c00d19f102e610c80650171033e03682dd1dd902d61768840813f35e42118d4c806700cc6ad8c5f07463532043c4fb0a0a242203accf5076e33da036c06d1afe02d40e08d1880db027c6ab8343016a0014675815b0a021dbc282857b1aea0e940368d8900ea363c26384ab180a300404782d30c92193c0aa8bb480eb027c6ab8d75074a02d43b780cf00ea340c0a5855501c61cf414982ab0262021a071c09f1aae01b46c48d75074a001467585a5016a140428284a909923ab409e80e3006e31a2067c3a50b4a0014675857b0e92174c6c688a7114a45347389111135a32d409b8cd080db027c6ab8d75074a169405a87710a021dbc282806d1a0617040678e45055206b43a4874318d23634254916d207e22e2067c0230ee21dcc04f8d571aea01b46818ea70b8205841d285cb016a0b04280876d0a0a363c26384ab180630043ac86ed0d921de42cb8b9d17fe351c241848704e2093c1698bb480db0e940028ceb0af601b40678d8f229240fc88440cf80da001467583a50b4a15ec067818d114a0a4c738849881c7001467587730eda216c42f914d115600240dc81e30ce619d431d8d84813f35d41638d8f0a020bec17f8505013e351c0718cd1099612bc1c88d03057e0a7c5da83b1076635fc1e48c6881c7027c1638d8f01c63c6c6bf40e39a8e02d42d187c9026e32d204fc2c70316171c2dc8d7f01c6027c1de813918d1027e163818b0b8e16e40718d03013e0f3463440e39b1e35fc681850105f60bfc2828cd109960afc257829f178a0e34071875883170b1c6c7800519d6140428284911afe15ec0c59149114a23e40d38cd109963fe41c88d02834f0b1c248818b016a0f34634809f1a06069c68c409f800a33ac6c78d7f0af6452401b809f11550f3609e80b483170b1c6c784911afe168c05a83bd076e31a46b4807317fa0f341488d891b0a325c2a181ad114a340c47c821900ca062a248c7730ee216347598850858f02d416082c71afe0224168849a858f170c1638cdd18d10b1e6ba87ff19a200146758037077a01740468fd3115615ec067900d1a0502d60028ceb016a35fc2488c69058e40348d98d56858f02d400284910399038e78e8cb4816b34b40028ceb092231a417a82ff1aea0b1c6c780b51b1a0a243ae82690d6a2e8c4c088db01c60e9c6818d471aae163402a40b580460b1c6c7849118d235d40028ceb006e1dcc3b8858b016a15c401f85bb1aae446c68140b5858e363c2488c691a5a35d405a800519d60584681829b11b6261c13383b3196a3c746a342c7804602d4696800519d61dcc3b882f505fe16dc24d85eb0e8e003c2b88d8d051209a44bc40b5892231a405a8d7f093a05842598d5700aa00146758d2d006e0a4c7018d8d0b2e351c1da839109520bec3b6876f05fe04b466882b903761cac3f08d75181e30343538ef3058e137c260c5111fd502d624e81610966355c02a8d2d000a33ac2488c69006e162c2c68d8d1a8e3c544058855016a35d2259c49d096635fc0d58d18896700146758491236631a224ec293000a33ac2488c6905f60bfc68182b7056a1ffc6ab8e37102a3f4c89d8d748923124468c449b8ee21dbc8f044998b7a1dc43b788ef0e8612a41c083a5001e35fa248cd2d000a33ac248849b0352340c0e18d7f0b4e024c6ba83a50762355c6a38bfd079a36246c284990a85126e24e849b038635fa24dc49b1a5912466968491038635fc24d849d8352340a24dc00519d615ec2d385d30933229c452914d11f2393c1f68cb5026a334224ac5b7029512466b481c31afe0edc6ba433b888a0cea246c45b0ff5122e17e82f3050d1206011872f244111be374901a88bf0c8c92a442b88b645f21c9c3230a5614441c944299116436c3e0442588b614fa210c24f054d0fbe2958f9687d3116c1e7c32901410f2e7478bab20d5034e29580d28753144493843a18652194c0668ea2873b0c041ce439f886a14f21cec00504150e6e6f9905087330c547d5439786123f121c9c3090fd10e3e1698ffe86f3119486b437187d221621adcbf7089e29721acc3a91b890d563d891bc835f0b540d74023804625621a7c5390697219c44a4215865e085219bc3f9066d0d261908338867f10dc29e42c58c56407215ec6ef23f50ace3168f98852b18ac7cc423b863218b43c3423386323c42111c10d258d0856330823e83ff18b48ee41c58636055a0dfc51f1b2106d63748315051506be129832d246506961848f8683470c343f6888c83430ca47ba41439126238c44640fb88a21fea011c023044624da069c4510a7902de205853680531c043b140238046034c1cf80fb028600a41a480b7038640aa0a1c02301a60e9407d81af0692050c16286a9205d050e0d786a30589034e1a480fb0696068483880b7027a050c16e81a501a506861a480fb069606fc84981b5035e02dc0e286730d3a1a4484a90970aea16842e788a7034204fc8a68fe51df6068c7278f9c838b0e5423381b483430d2407d834b037e424c2d380b7027206847ab838f027e3bea0dfc0fb016e0d2c1a481c3205106d607d81af0046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc65e406184d244ec666813518c9012600282ff05ea033c144800d0af6004402a85cb17461d7c382804902da2d8c8a6839d0496229c0318f4101bd01263b78055174e2e7c5cc852b0646495c7cf4045807e0154008800d019e001466f8d210af601846a58f41114e45347278ca91e3a35c478a80370092317201fc05500220034067806d00ca34ec806800519be01142bd87710eda352c72c8f4104c200fc4539143229a05ac78c91a108fe1c042c88d6d0a9e184430a8d0d00ea3562032c05500220034067806d00c201942bd80671a3634bc2d28f41114e2294455914d1ce23f4c72789ad2276328c65f813518a5019e0338d1d0b4a15ec8db8f410f9231444528ca1026a39c407e40678af61dc4280876f0a0a37ec033806f236e354c03580450af61dc43b69143229a05ac78c91a102e211fc13087010b22353c2a786110c2a34246a480758d52302a037c57b0ee214043b6850518aa319472c8f4104c2229c8a1914d02d63c648d0847f0e0215642c8874518c2131c63386150956300a035c8a7229235543a28e4480cf383409f81a9193d019600285070a0213ec2828cd91ec646dc62581a919a90186806801080ab00340088055201a352c2e58049052d01561de83a5201a31540d48d08809306a46864011801a172c067800500220732021c52b11c223ac87d88690f2a19e429e403b8a2a3faa008c5070a0213ec282801100c2092401d813f1dca01bc778403b80da033c006801100c200ec34986a90d3e19cc002804319de334c67d8cfd099e229c8a68e4f00a9010e002804319ca338c64285750171010e2d381b9114e22948a688f90086322c72783ed190204d464140438b4e06e44528e7111f215ec03280b92332349c6b0829b0532019c6c38ccb0ffe354201dc6a908c60124124869f0a0e13ec01d806f027e021c778841c8077008c17f84fb0a021aa42318049027201d42d3869f008615d4339800505ea14142e788a7114a024c09f914d11f2021c07a8157017a00bc2b2885109920fec01d8e4f07da3262030c0cf000a00342e581c880ab04fc64e40439ada0edc6af401180d601b2006c00d013e070c008403f9a4209a46b840319aa609a468e4011801a01b404f80cf0022317462886a5000a1dc417a82fb0eda0bfc0d5803118ca038c76a82870b6e16e478e82b7059203b2018c023189a00146258c510ee61dc417a82fb05fe1b241348289007e319c3a585b700622e8c4c085710b1a101201fc0230e0a0a6c15b897500aa2e5a008c00d013e01b406781ab000a010c66f8011026201846734011800a334c66b830105f60bfc1dc83b3074e000c66c8cdb1cca00442c68031007e32141218ce5056e33a410c829b12d901860028cd300be335c283850109f614140908cd90b1a01847b18eb9026e33a2030c00519a6335c17d82ff006200fc15b8ce90536261a021c00d013e01b406781ab006e010c09880610062023403d8d2b02aa340203dc03700c200c404682ff05f60adc00282f5051201ec6908cf704d20a6c5c9407b8b72001417f82f5051201ec045826911b502366948cff01ae362a018c2fb05fe1ffc15a8030811733fc1348dfb12f233c42c6803e80f700dc3528d2919de017c8b080230b0a1dcc3b8876d228645348188e6d1a36078c2c6807b0ae234944db860f1375018601b86a50eca0374030814b188234a468f8d1d19de0d5c2c285b3011a1f7c3ee914d11f239c40b88e6d1bea466474182650ca9018600282ff05ea0a2401b8d211ae2352c67b8d5904d23c540308ba11006202c7388fd30caa111c045414b806e052c6a98cf302ab3c54402889e829700dc030913b0fbe1f748a68e711e2a442467f8d8b026f1d2c24a4131801a027c03686a50eda1dbc8f34043813e01b43b6876f0086003404f806d019e1a943b6876f0f761a942dc8ed503561dcc3b8850109f614143a585eb007e3acc00c8e470952132c098917502661282098c13702620ecc6a18d45114633c2098cd711ae6228c67b4043814a010a04fc00d013e033c09887710ee6008c739805482631db403680cf0ede04c42f387b8826f348468d83b318a104c601180050ee61dc473985710b76071a04fc00d019e01b4002877105ea0bec3b682ff027204fc14381b1056a00c404f809101c71d44935409f8a0a1404265800505fe0bd41438d051a1a0bec17f82b51976345c14e84af17290246002809119ae339c1358c9a812332c4134826d194101ee2c486970c7501562f08eba806700146748267196500c63a5849a801b343c00280cf00da00340e68023000a338462f80371a461dcc3b8876d0ede05840188cc700ba00cc0dd87df0fba450c8a68e71014a3c546ad8d7b00f6015475385711a9a027c2cf8eae80f7001467085970b2234f41f58d768067317c06e8d5b077235aa018c161000a338462f80371a46056c17a82ff00621ffc02a8d7d0ae635ac01983b3077234f46ad85970b2601ec1448d7b0ebe35dc6bc82691e2a1ad44c185a90bf644b2019cd231ad6001467082f505fe00cc69e8597051235ec3af8269174500ce0028ce11c1a04cc6554031800a338462f80371a461db46a68061006202343ef87dd228645347388f151af600cc69e85870fee05c423f82610ab235ac3a291091af900ce0118161000a338469187730ee20bd43b682ff1e3a) (ReplayFast.packedGroup 6 0xe8c49844ab865e1e6c126815487470fb41d184ab0a56257a255c31d0672211c434833b091a277a1d1c50d12850aa649682a9011104460b5810b021a050409f831b093a147c3c48b910112006c2ae856f0dfe0b1c0b082a9049a299c116832f0bea1d1c84283a3022212ac4d284d9134112ae1618928874726144cf896713160e8c253c3070a1a461a14cc1611c4238047098d931c4638b414c83b3130d127624d808902d60504086810b14ce0c6c291856b0aba15bc34d901d0f1a1d4437f449b827e05aa24cc16502be45ea24ace8112a1124e22d844513bd1246228845b1395120e28881a6850f05940af8311050d0bd616a82f4859704cc26642bf82c2059439a812d057d090e165824288c71c3c7ef438185ba0e0222ac2c3084f0c24909877a8847134c3f444218fb6383a20bc16102ca0cb4958440f8a22442a202c31f12590fee288853a87db0c14183896487d714ac3ca408981120b744aa43cd88b620321d2c4cd08f907162888c3a811302244aa416b8a460712044d28f01121d443a585f50be239cc041816102be04fc09c828d057605540b58975130a259c48283a313260c2c1d287b1133e0c8c2958339091a211428587eb01ca0c6c90f43a592ce15ac2ae815f0c760e948318f8d04d2408a044d28f0bea39cc09f8139011105ae0b082bb02aa265a034d02702c2057c7a98fdd1f1e3bdc034829904ce010446a8e0320de1d1c836408982c202243a390271ea6417c7ee906f1dee12bc8bf408982be0a343ae815f0112003c4bc8e9d1f1d05561e6816b02aa3cfa0b5c29f02d63f321e6d02502d63d421e4c45d082d0e9e3ca86770a790e964ce860f132d0e8e4c3845713250e7616182de87230c8c4af438d85a6493a1c0c5f1251d0d5e2b5855d234a1d6c18c863c85f7027470c42f5825a129a176c6e721fd0b2629992a883ff091c0ff42c78eda0c6c88f42b58aca05842b78165056a0aec196873885531db418d82a9223d0aae3e0914485530cac12642a78c320a9c3d684f509fe45141798606854f0bbc17c914509f2181a042c07b01090a6e398818a852f10e479642718cc21eba132c6f51c6909461288a650886297a128c45708aa10f453f4243831e23d210cc45b088a2dd2101c33b166901be11f806f047107d622d8445165d076e51784371459070e01881210b6a0f420e0c253059a0a2a0ddc637241d06e60f092988363148c07f8156835b135c22b853e8357149c08f41a98e621cb401841a7861249320cbc4d308da14e41138492831b0d2c1f8418b8a661e9a02fc523203a40d409b8604806f00dc02f9193233105fe0fa8203060505b62db86c3006105ae14e82991fb505567a8829b1e51052e00d89128137026c04a802e826f0c6495a928d228a188401841358b7a45142ff8032826301e43fc41218bfe16fc018411f8a1a14ea08cc5291669044684190e705364052027c04f1cbe0dcc2cb878c820b180405383e48047008c08240fd80463b2a076c023081d038e011877881bf008c95d40dd8046236206bc0230db9033e01192208173008c375409f80460462048c023248d023e0119242811b008c39f408b80464902043c02302fd01ee011873280eb008c38c406f8046459a036c0231f4501ae01191de80cf008c8e440658046210a031c02321d10186011861a80bb008c871405580460442024c02303b501160118ea6807f008c459403380461f1a018c0230ae100be011802e80230174074811f0375003629987230f4d0026236851510e9001e12487be800300448068023008a00fc02a801102c200342e580cf000a1dcc28387710a0213ec28280011ec61694003800904c200c42e28571112e15cc0488f41114a39c44d6916d196e04d462540318046141428380050a0213ec7b1800702c21dcc3b8876d0ede131c6008c050ebe165c75385710e0233940c9847f1716137432984268013004402280010a0a141c002850109f63d8c00380cf001a00fc02a85cb05ea0bfc0048705098e30045ce92730ebd00260118011008a00042828507000a140427d8f63000e00342d28343019e00fc02a8161030a1dcc3b882f50eda1dbc17f8ce90b8a39142b888970ae6164c1448f41011e338c4bb8ba5174e2e74452853109921cac08d8ee1172648541938b63054e182c1289104800f001425484ab095a33a40038cb68003008c067800d002200fc02a8161000a1dcc3b882f50a021dbc17f85050af600c42cb8f1d0ae20a1c2cf85c50ba6131c453914d00022e9c5ce8171032e01045c9870f19650006011800d0af6033c00880550ee21dcc0b0803f0062165c2b8859f0ba622a477988a51ce2229c8a6876d000a0bfc17a8f1d050e1c0423f85050a02171426386c9008a1dbc0198049221212ac0008c051806023c26d8009032614449388b8b11c243ec41540499a3a099c6524033806634aa018c023001a15ec0678011008a00fc02a8161030a172c00287730ee20bd4280876f05fe141414480490b2615c42cf85c50ba6131c3af88a51802303c5d18e710a5e065c01889ad177212ac19384208093001417f82f5019e0a24006857b0022011402a85cb009234946a78d830b4a3d0413488a7114a2e8c8a68e710ebe05c44d6800119920e0425480068093033c006857b008a01540248031012216947a088a5115639c47e989ad00c2)) (q (ReplayFast.packedGroup 6 0xc8c2a3cf7110de1402229c341068a114c2a2c60d1efa3f122a1c253059a3f42292c4391d4514062988343068a192494244f386860d144878907123610ec272ce810c923ac221dc4e508762734223890c887710ec21c891a89cb27044f08453121d137e3b38347068a108427944cf958a033459742e1849605dc2f381d08533033419084450a520a643fd833b05c23ef4448448183b20bc412c820b0932013401743a1874613941d0442f848e019c46144178c5a1ecc80e43ed868a0d1c3f8404186ba14640868fed0082173423a847300c202f404d85db07b10eb62f7845d07b10e9e1228da0874b14f42958b5c87470ca42228653092d0e6e19087fa8703143c0694287860e461a0fbc24f1f69072e17b91208387211c434883f21f60c8c2958511074e120a0d4c8bb117a43ec4719224834f44e403e41718c1a069a0b2c26d239605c20b1c5910c0200c200cc0190745058600c83ec82bf00641d240858032021204dc0190135048600c812082bb00640d441598032070a09ac019026904de00c813680bf006402f41558032120207ec01902b903b600c80fc81d3006407640e38032038a06fc01901bd037600c80dc81af006406b40cf8032033a05cc0190171027e00c809e810f0064043407b803201ea044c019085d01d600c807480db0064036406b803201aa033c01900cd019600c806480c7006403140618032018202ec01900b9015600c805480d3006444b403f803200fa019c019006500c600c8030805f00640174041875a140c8ac401982b215bc0af8155003201a409d814105ae133c0fb906d1dee3e3c7a9905f09120104074406982c2057c0ac81c7027e04e400c815500d20564044816102be071c09f82870032105c4c0415582b205840af929b251d00660ac8089062e0564044816302ca006488f81110ede3bb41c087be803305640af808920ce058418e8019028a0b740e58697099e1f0a00cc60902b215942ae816102be07240e3869702724a7c3a582bb02aa264c48280190735105e0ac815f204e4b2c77b44058a1e0ed6182918687372614241899c870305641c043918c1e110c2888e84857f41441cd90d9076a37920d3c517034d056626f824902b2133c4ad41599262252c26f821302b21dbc197850112a2240428889211f06136c2028527082e0afc50141598722257c1848339108e21a441f90fb0a22069c61d857d02b214ac8c38795242217ec33b85a90d6a246447e888709ba22da280c317223d13ee228880c89c704e40e644e188a2461a26fc4cf120224c44ad8925041a211c434893d12961376288833a89b7116c01e44d58a223b3c44644d186221382267c019120113160bb92148987147c3c64047839e011c0e444b384b2239a257c8b1119103a60748e06895b1c7c12d82b8895714cc23888370151003e3ae800f0ec51276373859c8933091c88e407d8636454a01cc03900f9125634887be892714cc39187b1065e1eaa09ec4cd027a0f52248c53309210fb63da912905aa1c9432c865d01c61d721e4c3f924a90b3e18283ec81af0b3c06b43ad8a320f220bfc00502fd07de2c581f685630eb41584491825a4a9a20bc725082d0a9e3d982a682db05940b642ed8a360bb2138c32f04e1061e18a81868807147c94b408b85f2022a082c403020910ce311921683d70c2c0f5442f8eda3b22100c16504010fb618f911481af0cac06b436b86423dda147c36b051d0a8618282a0879714b42174087859e021a180c2db2591022e180808a874b14cc0a781b903510e8e29981a90f550d5e3738f90869b04340b543378f624692163c7b317210ad6373831b021a1f348fa84a30e8205aa154c1d925710a6619084e309ca10cc413887105c248120ffc3370a7504463b692b281430cbc181402b8a521fea013c31903fd006600c82c6804314ac7904019863a009c4a58931004204440af831903fe124400c895112be24e4295850f0ff6476c182889b1252042c14387db2401009e0108111063a006418c816302be0cc4050862d04220534013894b1262257c49c89290a56143c228802a8143252c010811100321244492895112be24e428780a082a3143c0a5c3050919009e16682868033008418c876d0aba00640b181650606148c196832f255604440a8901d0c5a052c248895506ae0dcc013816b027e05040998a670bea11a414c8ebf01b23792013c14b09220cbc955816125820aa4829802707962492015c3050ff5009e197802b0ade009c3d287a3069a46741d28508855304e409d8e7282a31ec44aa41118632058c0af863701860842010c02101110316222921a804300640138111018a054416383a3049a2e4435287b70f6618ac18e814d02a615940b0802106620b4424c8a67055204e404e82b50576214479c89210e0a14941f6883f24aa24c21f6d0fb0f26257a1d1c019004e0444163831d018a05340a98151015e0cbc124893107460b0416e82df107e43ec4af849513c90e8e498816102be126424e83ed01060ce40e6883f108a172c1d1894b21f61f5c304895f092a277c2498680893b24c41f68339107e211487d87eb12be1254072849313b10e8e3c5878d0ea21f02154c55d0ade1bfc18d878c822312742ae856f063605ac086810b02220aa491e87b70dfd0aa64a5811102d6042c086813302820b1c0b082a90956) (q (ReplayFast.packedGroup 6 0x3f41f08401036200ba07ec5230eda10742848479018101ae029804f07fe03f43d8877f095614cc1c1806a81fb397c0b5804f0c3e0ffc029835f0a4640d407e83430a660e0c72880308687014c1e184ab02821d820acc31b02b212ac3d89035203a0d0c0278407210e03742ef87210ec205141eb434386820d0c84e415982b20d14029c31b00a6421c1a6816a868b12dc18d8345058e05641a08343087e423a25bc31b068a0b1c0ac8466868b0564027834106861184847843f0f6642720acc4b70a660d1402789570f624af481a901d001a1b942ff81590d0e119225bc53308f2049c2644345868a1c8c24d84cc868b14cc1e9849b099213342818344893704ac0608409826605aa1a2c76d0a66148c28484770e6212f4035834508a610241ea814d033a051c16b86fe88a705ac08586ff0c62165c5b743d3812a030424d434587a60d7c37f810b0c4d030605e80c1005d04d63cc8134833b162c2c4807c831b06244ab819d12ba0c6c3e68609066e127450e86e7056a3e444e7925b031906764ab81890a56257418d87cd0c12067422982b5134606361a083450a1e113c0c691da833b127408682b502d6246c0ce89cc88a7127422984e512a5114e24e852b021a0ad40b584f313820676057819c868f0d2c42542278a1e23dc434833e833b0d041a2850f08a20fcc1a5853c8313062408f819d021a14444b0893312060c2411389470a4e135c4ab8935068e442c36488d323ea13f449d845108a614f44a9889b0f6a1f6c7fe820d124d0d1e475886909ba24fa113c51d1f2211c424886c9125e109c16189571ef624aa0cec511068e2584499893b07e2251411384d912a624d44ab85ef0e4606743da8759064236fa1a3c9611266240c1f8894509b224d44ab8217061214443b38347068a12dc41d883f1122083429e819d0a9112de174848d12a61ed422e893f088a359a255ca0509a627d2247c45103ff17bc01a404188ba01020c4c1890a56144408f83f1091e135c0ff82e905c6255c49a810d120624cc260848d0d92254c8fa85ef1276114401a41ff83fe24ca247c189128d0fc64a384d31289062608f8189120624cc295851106460c24246894512a6136449a89570bde153401a41ff8a56144426f41899f221b242608932823f06244a6811f072624ca029c0531e3a3e2c03e411f926625340c4811f03fe251c1f8810d12890fc64ae894505da255a0ffc3230a561da41a383450a1a07fc42c894712ba240c16082e3091a254c4ab83e78f6e019439391f2869b397c03e41898312255a13ec65d053509963b684ab069908ae2918264842f14a449f4189823e06244b0893312ba085c4814227889e151210bc217129a251c28883091276089c3da8953084a224c44d88e30fb64afc0b7820d067218244918927063e0c5c06187e3223a08ac17a892e844f0904006832f0c8a249c14c893e842f251c4a6854b08a214fc44d87db041a254c0cec7230a6609c4493418983121ec44b0418983120c6c1a08347203a40d48d286c9042e28644e789f90a1a18ac2478a1d033a224c50c8425123d085e4a390350db240742c8831b234a153c391800d1cbe0484165816a831312dc18d8341068a06243d88a19143a143c227822713f21f34304821707e1089e2878341068e0d1410b83f10c1201f4364848f044e14fa10bc86504f9062625b83e70636148c80e9035234a18243648189042e153c4a3421787ce14c41a08347068a28644fc8a1d091e113c10b88768a9f1b642c88341068600340909090896f0f9c1a08347068a3e6424e859d00ca1edc304804f0a621b242a7848f10ee219c1f884b713fa0d3c50c454f93d60d3c4fc44b7886a112421b89d5069e42d44de434f8cba003208fc94d023e24ec08f854f0a4e12dc228850f069e04340278341068e0d1429c8d391a6e214a1a7c50f06820d141a7454f8a4e12dc1a08345121a143c2a78551069f0d3c0b545518a1e0d041a380f7021a44fc488454f886e243a25bc95d129a153c49985270ece0d1c1a284b68a9f144428b89c68a630b144f78513138d0b16286850f1385047e08f895d129a149c49983090a221d9c1a38345058912de18482c590b20ba43f4411f823e24544d582c51432284c14a8531141d0b1648a831b058e006c3d88a12823f24cc08f84b70a4e254c18d8341068e0b1491e87b70d9227d4286827f0a7512de15a8956823f149c18d8521068e0d0c08f810d056a055c057891d08b610ac29f82c11122225443c87eb096e3a24072411f8a4e047c1a3834505d20bac42c81af8a1a251208fc54f0a4e0d041a381af123e247448887b10a1a047c81a88930d9239fa0d7c527068e0d0c1a2845b085614fc448889b10f21f6c25a84b70672046c14e82e505c60c1441d850d13ea26344fc81af12f5153e2938347068a1da4272832313ce243c15a89d10a1a1234171885883ff0d1c1a2853b03fe224417282e31075139622184e483ff0d1c1a281ff05d20bac42c454d888a24fa2a4c45b12a5151e3df801a809f0c6c291804f02d6014c38583730b2601f2298c54913b50d3e057834f07e510fe298854d137210fc4f04531921610fc4874441864e151a21fc43f0882246a272c53106860d14272454d88b2111c4d7454586820d142a24439861210e432687ca8a8b0c2428b85448a970c2428b84528a93) (ReplayFast.packedGroup 6 0x1f0481a901d0c661bfa270c62d004e01f42cc86fe886318b424c4375815a03f215ccacf0572088c0868f9115f20bb4364850f01a62c1c449830d1edd0ae657e850d05722bec1d1833b1572224c47181bb111a2c1a15ccafd0a1a2be42b7845101a613845838891079e43ec4368ab903b216f41938ae10e5604b48bc82b903e20dd405d8afb015a0f7432480c7086116f67b88afa8b770e0460c45b9817600ba2d9d1ff07a116be262806681470b0c18280a28b5b40d403e862d0f8116ae59a8347868e0cea210c4211135169e18491868b4b076412382088b4711142288bd88b3f0c1456e45938a1a143c58d458f888a114460c458b876a2b641fa8adc8b13050c29e435f86be13842bf84510a1e161c8c3830515b20acc56e458796be0acc5ac4583958a0acc564457f964a0acc59044e196060acc583435f8a2213842bf8b0915962d04190835e8aff15bc191852b061a14443fd8feb08a215de3678b1a89c32b3c5688adf061213822b7c51115fa2be4446914101a5157e16186cf084d152623885191ef5134612381d90a660cbc33082710e5a1cc426845458cc21f8a25bc127005d10be024830280bf1c8c02f84cc851b122c7a5828c880b01ec8dd40178a46005a077c0ef16850fd63db862d04764a3436c842e854f19841538ffd09ea46ec390871b0a92018c93b434ba51a01d20a8c34b07e903be0a880ef08820a545a3415195fe03bc202855f088228cc2a284b7050e05445b98b788abf03bc22082b3168d15162878b1c880b2bfc0778405088228cc2a28b4708821edc032859d0dca157c32f8b4b0a9301d494e4545963a2d2c5548ac10f6602c42a2901c880b110420b8b4a82a32dc42028b6481df03bc5f68a3303da2ebc1828c3302a215ba15cc32b05aa103415c44a7817e00ba0a8c44101de28cc00d87b1186903be5a28b4714661104077815115fe116c2a482b516962aa42538b368a9328cc0a88aff155215d458e4151968a1104077857703762bfc5a38a330a92496c220820502a10ae607e82b9017e0964017415195aa054458e457b82821d7a0d3c5cb0ea2069a102c52302161ba416d92b7040a05aa00bc57b002d03be57f8441146615fc2bb85831689005e197831b0eda41e43d88579206a407436c86e503ce033c046864301de097c00b816a8b072aa42ba8b1d168e15e618d87b1206a49e406e86d90af115fe22085770a462d1c2bdc7b1251a04dc95a8579819e1c8494e457795fe2d145198ac109be2caa083c475020d15d6183845b0a1e02c4308857723b613ac1fb886b0fb6207c2ba4577860e224c44d88190fb615d62b882e724a915c6058861103dd15be61b90f5185515b6319862100610a5e29480cd0c9a0a5a2b5d1690cc20cbc2f887b524121ea438d806c8ad3064404992ac89e717c416e9292895701b4355444196922d0c2888a3315fe0c24220925b0a921fec2228b2a88832bfc2798a33088219842b484ab22522d1a2b4c3090ad5159e3da922a89a301b403b8498888328cc2208aff061214442798a3303b2159c2558b4509a22cac294833b01f2224c58e88e3044615a4207456795fe07142b38825044615a2279cb4315fe28cc18484f30ad70ce4423886909ba2caa2b4cad50d9e2cda2b3cb4502e22c722b2cf431181158e330832f048e076403b827a8abb14a45f2455b8a2214f48a088348ab3092c95744418882154e2948b2a8aa305cc0e687510519153e3b88e408a9b07642a5c245241d15261918b4a8a8b18241b5401980321e02298c01911a1140600c855289e70c8456044e58c5e030c5bb41eb91c61d9c95f81eb1cf10cce1848321066621043b38f830c1e075472a81eb89d207aa154c2470551137e3268298898317c473744bda51221bc4154391861e0e4225bc44508a2304a257c30d01f10e8622283a089570c7c5754481a30212bc36a44419552136c5a2443fa4c200ba21dc06d0901101e16d896888030c8c8798f9687ff07649508da10c8a031c14b434586460c1c879882a835314441a240438352010c33e43f180ce08fa1f6c4370ca644c21d6c4430c9244c21c3c44300790d7e36781c4869b478c1c383d4868b20d48a0833e86871c1492841bb83b209140dd4107820e45620e1c1c31c1d0d0623b8030858b146c01f8784842f096c8b941afa3da3edc37482db00c61c9c3ae418d85b61bbc2f8876283131c9c38e803082b31b240e040898ede1eb417780890a1218048a241218cb20a9a08fc6330f19006600c894c814f029c017409981323cac049802e80d70d741d64019823e06341f8818d035e047c0c68019128a136449a401992ae062400c890312ba04841c1806b00ca1522090c18d0032240c0c4895d22f20564497812112a5056614a85ef07ce013c5d94121888224fa035c52b070601944a9853d112221b4280893e8033258408f8189031a257400c815880bf1ec4006901d0b7e017a00cc3f1068a00641c1895700bf0c6c3d8800d01ba01942ff805e80330d1400c85330f661864312903502ba062c2df812110a21af4346401980321184035834106b634c410b82c480330d1418d82c70c62187c1a1815d0032062c19785bf0cd50d1680e83438f62255a162c341058a119421d8d330a7a0fb444940fd863605ac0d88109005d01ae18d804f00a60d841e0806b203a1ec42558533070a)))) (q (q (ReplayFast.packedGroup 6 0x157c0ff802d01a600041ef82cb1d2a12fc53b8a4914d211241da44bf897e15fe8bc900d05e90f7e295855f03fe034c0008e9514b6293c5228a51061a112429e889311c60f7c7e5877a8abf034c51e80d3000200b40ff91e9051e11842af84e5951229dc534835309b213922afc02d01a607fc8f484b9072613fe51584d914611396224909e83ff07fc0698a3c883336fc20c44bf9462289c2af8a2483ff00b40698001097228ec2958309145a28bc07c843703fe28da25cc0d314511086537843714f510663af875d0bde1efa1efca5514b622345224225844a02a21bfc317021604042e0436189ee394a165c0a9022e08967bc8f90805b034c51c400181864b1c01680011072089416582b30db21b940dd866d021203fc2198235071200c2165c225107218dc8de92c701860c5c3e082cb201a42f435486a32416385a165c225237a1f0441c8637018614841c2838308ba107420d83e107be0d84034802f024e07c2112c839237a4b1c11287c10e8a0b2a112c8390c6e4b1c06182251e3a3cf45b784ff06fd089631b92c70186148422e84e5083a140c1bf4001805a4b1c061852101a60c5c9058223021204fc09980ff046a00041c48385147208943df862f083207c420f841d210e1a8c2bd44198f7e148425f84b90e3a10842e8422581a6030c90592c7027e04cc000802d021203fc11a807f070a28e41c48521044a0dbe0f8875d1e3a10642bf841e844b12fc25c871d084200c42f58763044316640e64001818600b4963810901fe08d4099813f2416209418b84cd0102171411291790e3a3f0c2e6836f0002088419885cf0bd21efc2e8c2e10061088618b82212239173e2e2871d0b9a20949638fc3027e482c0618317066217a401885eb05c241943b1436fa58e04cc26691791f8604fc0c8836f0bea1efc22e83d68b9b18d4311803086df45e42e28317066217a494a85f500d20f5211ac36f005d0896963813301fe04fc084802d044a4984017819101010896069882514b2088c5438a93148e290c8ec888c82ff14442868a88805b00b40dd80d4805b4b1c0618521005a01e4112816d2416042407f87bf005e0f840bf8001109e1d743b08f1d1cca10620bfc0c30a420c5c0bf8005109e44ba112c0d302da088c5438a590a1a2a5454083ad152105fe2e680d482db0aa406a405587c20152016d2c70266209406983172416088c09f84cd01aa07642e8800502ee09149078623031205b40168235044905b6304824502ee1c1492581cf02da05fc18e8a870b9e14344708a59257e2a4a2e8c0c3062e17322e7d0fb0f2628f22e6c1d9048a08222e4c6e9107116ee23385b9883246fc20e45ab88b611142288c1687c701e4266428f862e421c1474275800a09d21acc0ad03e20f8c0c442b1a0b20ac41ac908e8b171c743a282028b0714fc3f780e48aff18bc233456f9bca3afc06c8e2a884343bc21943a386ce4b6a1b7c0491ec909ee22b844508a22fca08cc07d0c6618840c481190061080e2b6807c823311dc3634025804a11e471d40d3840620940698b2704f62c2408c8acb06422d7416d820516be07143648820823311445848b5d040a021c5af8af506120c7c08c87fa81a7080c41280d304f7143c288859304562c92069c2030202042c41280d308e2147408b8709246202ec04d848f2201034e101836f104a2be40698891112643ec43288e3160a15bc4128af915fa2bec295808715c20c9c3c9870503b2081458391ed05b604047b88b03048e1c341d1827b0c1201b43bb85d924a10e8e05780bb109600bc1a98c1b15ed0dbe101882507460814270836f08422b241d08b3289c3040415cc1d905710e8e412835f11361f6c1d18e0f16b50ae6122911705721c342dc43a38202042c0b580bb017e00bc15c83a286bf0e0459142b985ae09140b98093200d080e15c82030a22143c1af8223021a309c1768c2486bf14345a0420385720c5c10180a90a3a088c086835102ae02bc2d58b2684070ae458482b916ba2d0456f830506be2b2c1908339108e21a4101435f966a0c14294833b1126238c4468587091a0d1e18f8af50e5604b41c742b986be0ae4287834704462c8a1a3c2b906be0d1a25bc50f0a1a30721a3c50d0a220c5c2c98b3f018646f431b87c10932173215cc35f062e0ae4054851d044604341a88157015e0d1a1b7c38106762c621a3cb31068e2c8a15cc35f05720dbc25b83a387462cc225bc3230a560aa40dd858b075a2d521b7c36f16620cec44d87db07462d6c2708adb073a2bc21d1c3a3158d0dbe21084dd0b750d7e1af8223021a0bb470f836e891f04ac25b436f86be02a411181171f22165c1b786c9021a0bb415c83230a5615fc2e48b331632123c2c5457f864614ac2bf858b075a0e8c562457f8ce63fac2bf8b3307da2b221afc35f0a2214342c98b3f037617321afc2b9064614ac1af8583055206ec2e4858b965e2ccc184848c8b0717342c18ad307462ad22c1c3230a560c142c5848d0b05173655f83a11651160e2c183a1165e0a54599458b8d9e3faa1afc2b9064614ac1af85c915a62ca458c830508a2034c246889311c622342c545c9888a0eb419d889b0fb6383c2c5435f8b920ae41af83ad1579172610983e906bd0ae615c8b048b8f04cc2e0c157094f02ec253456f95720e8457d44e1862e0764195854f09c2) (ReplayFast.packedGroup 6 0x4ac093848f17fa01243f191f6804b1c8c2998317002a004c08480bf01fa00740ab813b09ee131c42891330ac21554380875e803317cc12586b10f321ab2008c001062e004400c851d022e0b24086848f0176055a00cc0110002006404d805e8033000400887230a660c5c01280190256049c09984a702ae13dc09d8139098e403478d88510ec21d7c2b085550aa21c0200cc01100021c8c266801d00e6006402cc2dd028d006600080110e46133400e8079071201cc02c80130a66132c23b8025201a07c41b084a9006e042c3b7878f03c605040a685b904f60db42b787b500d23b5404480b301b606dc001801910064682059d0a51fce371445190728033022447c85f90e2a0abc00c829d1cfa3cba044ce291bc6036475e4069828215ec1108700806f1c8c1b0846108ce030c90587b506dd009600880010e4614cc3b78317183600740968127094e04cc9638157027604e427b84c7004a39841e1875f0b2e3d1c0ec832f029e02441008302804b000400887231836007409384a7062e04cc0ab813b0a6613dc2638025027244da012c87d078e104a00ec7230a661dbc18b8361099607c41bf847708f2129c0ab8109005e012405691b501aa1ebc181823705ea1a3a00ccdbd01b23872008c0010a661dbc18b84a901a6148c20b809b003a402c2388117044602a40868f910e5a1cc409a8509099208941e28f17078205ac0b18089070a051c05d879b0b5600bc06880e722be00440d980b280230e541e083c5000600442678025003203240658abc804b37746f086751bbd0066001815b00b64a2c00c40119c9a38fc0088d96803b034c00e80f10136000429185330ede00dc03480c3004a129c0a484cd183601cc5db819d029a051a0cec2c105be211c4348593046905263b785330a4603c405d80c307ca142423b8025082e16ac23283170e6a1cc409a815d25a215b4019819d0f3607cc08881d901aa02ce77484cf1d0d01a6078809b0a660c5c0b581b10212050409f8069099607c4266847701660524024837482930e2403f856d006201f40ce8220816746d406a87af0cca07e42b6911c80d305ac09f814102120c5c0d880f10136148c29987350e5a1cc40ae92d10ada00cc0ce807d0f36166403481110462012403f84c907aa09cc13d8bb708c20ac47f780031b7a3874059907e813704ac09384a7081100de069801d01e2000420b85230a661dbc0f1809b0176030c23285ab004a0f94253850908ee3da486b8149099a4354039838900fe376c0189005208e15cc2d8829f006e07ea0a4c76f0a66148c28484770e6a1e6c12f81f3208d026e20b853302d604fc04d8149099611dc13984650b56389a139c453107105260b58141027e026c3d080f10a4614cc18b87350e5a1cc40ae8fc30ada00cc0ce807d0f36166403481110462076445684c907aa114c13d84611cd6052204dc16b082e14cc8da80d503b206ec08884650b56411c0fc900f1f861eba00ec0d30a460dfc095810b000214cc00e84cb03e2133423b838900e615b40768147203a0774139879f0c0d0076291837f02560074080810b0a660c5c3968731026a15b4076901d03ba1e6c30382730a06051c264809b1cc507ee0fd8002846305740ce81cc81e318843e7807c81a70004299831701a6147408b8223015204347c8822506c6055c05d848f20163ce479a838506fd034e000831701e2034c26882310df22c141ef8235985e163c29e423181e208c416083788463034c37c8b0505be211c434822786762cc2069c0f101a6000429080c3258e18bc90581330216042407f813f02da08d41138231053614cc21980db083a1a4c281900f09920e140a444338a661174348900f02910a6e26c8b3c846318bc06185210a6608c421a8457088a107428184c9070a2c32118c0c324ca030c3548db2844f03c4000816d258e042406180ff046a04fc0858133241618bc29085331b56089c118843508ae10740a48503232d08c606182310ade1a546ca4231818614cc8e187ac81e300043e18dab0a661dbc18b823108ca0a6c0ec832f1fc2198c33283030f56057421980f125a2007c23c84c910a213142f6809d245d10ce00085330f8608c4270829b8df22c143e185ab053630bc1ef853c859730bc29e429b85ae20844b98fcf05ee155c3d591950f5908c629983170a42030c9638825021203fc0998231065e3f84331854d0f5618d40ae42319b5614cc3b780d5046a08c417c829b0f46306c0f885ba853710cc0c5829b02ba1cb42e68177042108c63d587ad1f864b52113d085236a035481382310f5903ae22d80ea81a7000418b822709a20b2c0698b0487bf226c3ed8ac7064208342cf833881a71be4069889b0fb62b1c1068b5a86f3042c0b9824b104225cc24590f90b223f3a165c22701864b1c0b6813f049636da113c0010f86089c2d58378844f14cc06192c7027e38b46f880d91d82417c0fc8fe101a907fe0b9824b21f1034e29f833b005b114458c400181a628f4069800103fe12e401683570b5a1b7c08b83230a560434112816b0176123c53a822724221e54382864503e213341c1803f0ada480a113c52b044e2a02016c0d3000212e46da81ff005a0acc16543ad8a461c9c2c58136859728dc1d68a2e83ff000406981ff0abe0f7c53c8a6b08920b2c5258a971516136492584d487bf)) (q (ReplayFast.packedGroup 6 0x2e416241e5849e0c2c42081e5105209ba0f2c767107e210440788e303c90cb6196872505aa0eae092928687470e8c071c3ab01c610ca1d5c3ab076e0ee46e443a3a4f6376a10ecbf9043a1c0212cc6330de201f20afc48f03e1048601985c50479040e2188850810b09640818f7280c71ecc090808500c504d63428581019d034623881350a66057c068872d0dbe0b121c5c6091c290bbe3d89279066e1b9c3ad82f105de12ec30f807500621ea42da8758858b3fc405041358de20e8a074c4030a3e1db43318665019e03a401f84730f3a130c20884a480f7147c09a81b900f5013618d85231f760132019c12123763ff427a803284fb0f7421e406382421ecc162803f0c4a114c031415d8f6609f40ae41eb86120b0c0f5838a83a30c8c42441778bd605dc0e842178f62085a156c44b18110a9e3d88fb70dd20b6c31082a70eb9085e7e087250c860b5427e84f50cca198c10b80310dca0ab43c2445380f6205a224c3dd0c92149221ec52d200110ee3da8fc0826304c47a640b586420b0c12780b523a910ce85090d107663772098c131086316fc806823c885f0c5c03c41658b0a0592216c511257d02162aa865d0109109e2228c1084770484119823b251a0a9c27a8426880b04843d984050c4a4512213c6d90f4e1974018427189ea09c20efc1df07610ffe364840e85170bf4179828a848b09141ff441d8ed20f7432491231ee210b425882e90fe1106e2f8876088272b1c3298b3088130c7c57244078492230a1f6d17106790f9618f87fa87bf0c2407c43cf88ee45ca1e3c4510ab50f0e124865f23e10f060c781cc877b11440ed43b186563aa2107c005041d043e3d9810e872319341c843a78c22113c1d3881d1f710e9e2878869107a3efa05bc52b016e1e421cacb19074228b21c3cb2106ff110c58c42738a1e09ca1bdcb5f106a2aca1bcc53d069714a42958b3485032d5c41a8aac836f06dc26341838a520a02056c5a30305012602480ac867f143c1f642818a1e0cfa0cbc527032d036616c80d8819316ac0644275850209d2153c7b10695005e153801686df09242b4436d849613ca0d7c7b7035d06ae26981aa86c714a41c3418d8f6a06321a7c12709350c6616d846e86070c6421842a78f620a9a17cc00101dd0b663da834e842f1c7c10b42bf83b20e9a121c32b0485065e286819685630c64316878c855f0c8455d429f86422b1a14ec32106462b2a14dc321158905763d98121062a0a6c02e84f70f0e1894031815d247d0a6e18a805d0f11056e395815a851f0c8412d428d8f62003213dc52915f509ce2ad88350c2a13ac717425b8c2a120a128c32124a908d628885a6846329fc520864b1505060e528843714a501468f686ed006101360c18051009a05aa107c1d9041d08060c08200823f143c08f41a18c960682116d2d1085d0896253814d11cd088628c8367093d083e0cc820f060507ce0cd81f284232b8c7b8420f84b6066c21d42018ede0dea07ac2fd01ea01220fdc533201d07ce39b82ba83bb0e845af41b79dc213220b9c173051904be253814d025e12ca0cec761033a1d8a0d9c1b3090a121c09f8f0a8367429409f84891df9058e0b18ac4836322b477184cc827b0e0c09e876080533c0c014419d8b3206220cac1890ec1062e10785950411060628292a5060505fe066817e815b00bc25380ac82ff192c59a4163965e0e845ac415b83124b442f441498be20b742ac40e3877a0ec46e240d981c6036208fc44f079d044657d80cd1571043e2998ffc81fb044c92e40f185b21302073c09d0b8616dc1eb40d98e461ed43ac85ef0039034e191831f15e9008622d802081a3033c0af40cb945610f4517401d88e214cc39182c90f6a00740c540a189960076263812b17f9006618c86e5023d004688e822d0221000618b80010ede14cc008801d08e2147408b822301520434284822502ae02ec247900b09920e141e08f4f020a0dfc0128ed111ce006417b915f0142143c51640a181220282064c0c9088610dc53940c994fe113c53640a1946e28a45118a25145a113c182839a812314a451740898a8214f200ec01d002228e203cc76f03b20282034c0c30c6e106a012c317005e129c0124037862e129c02480258212055a00ec001004a04b417a81950039009600087230a660c5c01284d10f6a03541a7800d0482196417c808900d201e401b92c708c102263da8723183617bc00e813b0ec101e600080250f6a090417c800d0cb20d3c18b84d101aa105c39180110a6601a426684cb003a01cc23b80131d6617943b0875905821b24905817f14520db427282bf084e2932034c3170256049c2538bfd229e4af4056806d0062123c0c08210804b00043918069004a119c2328c1b258e04cc00e40698e4614cc8f6810b0202209420382db011204ac09c837f094e13dc27c84c700d20e0c01881dd00f202440a7407981aa01e4056910d091d01a6044828f00d1022616d810b0e461334618801c80d30404095813906fe129c0878068804b000439180251836007409384a70a661dbc18b8133027204ec963815709ee131c04481d9065e0c0c059cf27249d022689b80799cc20f0c7a3402580020c5c012806900f204ac09385c680f3004412880010e46133480684ff21aa3da4802829f144d01a6391853309ee13e40a98361098e) (q (ReplayFast.packedGroup 6 0x224444d90fb0fb60174124809702422bc474882291565045616b831304a63cac0ef8fa7022a00ba02ec89b0fb6224c40c81991d9a0b5c085816b015e148c5828aaf060e25ac5778a270aea08a492a845b15ca0cbc17390cb24c607a4063860902ce01f4906848b0dc2017413f86d683332c140f08199021e06f416b8104837b2abc591822907f206f20dac50d1679066616b8b05020a2abc5aa8a390aea2c8a0c4c7b51ff903b65c6927080eb0c4c3da80751ffa3b445c7409784920c4c163862b172248f404b86e10d220ff429a81b91d8e03b423e8283078504860b58121185a3b420bcc1792521022e085831304a60cac04581c0820b04040858313187214840ab80bd0182123c142406f85b6042c189876d0a4641e40b586e9063206d495b828b05ee095c2ca810504aa062402581e700de066475b42558a6a0952121c2530d76090a0bdc2d702f6406a142c093028d085659d84d31689048633087b302424a720f0c32b050901d63da821523760bf417981e1248a01d2028c2db23da1c8c3f186650cc6033c028863f0ebd0e9659d836316510e565aa836316610e1e069833886f7151422084d316510a160c7828486cb0cec552434596462d6c5828aaf062b481c51c42c5858a2cc45ad8aaf06c62d52162ca3916262cc45ad8aaf0082382459142898d923e4a13fc6650cc6033c02e8e3101d909c613881568323001c3df87510392019c0c8427784920fc211fc50d035611b413f42398a522a92114c0d324a906be2938552833344948b582770119064e1148199087d035e12983b1000a0a2204fc1930bc2073a045d17701ad01161e18313011608e411f865b008a1bdc04f4191832601840d7408b85fa120c0454097862a18ac91e851f0de61b8403381b90d5a177407640818322025c040427784ee489a115cb3b02de2a9a0eecaef02de2a720d0cb0315fa068458441bd8a1e0e942288a38835f3b64018418796ae28ec1f48b5e82ff07542b2816e82bb03bc0c3817f082205740de822b03ba06bc000882f1082211c471886917620e041bd41bd845606bc0de422b83ba0e5459341b7915a06da0aec41102fe061c582815d00022c8c1478aae82bb2d6c115815d0002164c190834b14722abc183858f0ff506f65838001142228a20c3c0ef082205fc0de854902fe10440de8411187214841898345058a12e4000882f107e211c87d886902020b6c0858157017a0304247814700e6025426687050e4648441a58b41147a061c58b434595f628a41d08b0903bb1ed41b241bd837a03ba0dfcb3303ba28ea0decb05037a0c4c290810b0002055c057882f108a1fac51c80c5166106f60ae8b5d14720e84598417f82fe03ba0d0c50d034105fe244841102fe2c0c0de8b210a1e000451b8aad08a23f64183918716ae41e45ac41bd882212240bf8b03037a2d5c290831306420004556820d038a2104364881905b6042c80d815702ce02bc22941bd8b9206fc5568b59068a2cba0bfc489082206f41dc817e86ff0dec593433d8a7a476c1bf417f82fe387c000833c8463113c1c3417f85b61ba4259866d040a093406a846501924134743864d02fe08c21dcc549077212e417c833c87730c8418a86e90b9206fc261834b0c1212c459a8b411566110c1dc433d864220bc4238869067a2ccc7c18aa4897314442868b3e89630c842008f7f060e2a920dec489096210420c4c3150dd2130c318861f0312042c1a782db0632051c0de875e89671ec48e044b1800228a454f91e915fa14341f48b0920f22c1c24fc27b09b51226244841083eb07d451b8443145d122651c8b55160a120626f8b3088372cec22d8a30882303f455a418789b2120207ec0fd158e061c55c829d159614ac184851105b6288c2468411158903f6563818701fa2ae420d818d0f6a0d9455f8ac10356224c471840f085a1b243048e9288372b1455c830900022b0429380f9104a2aea07ecac7030e03f416d8ab915960a742888ab915323e0c562841114450566392841a81fb2a6455c80fd0f6a0d940778159031a2afa0acc5270612144426981ab0fd2224c18f88e30626042c55b8159081d03f6288849f158a00f47c18527063e03f4560436585b60b648e0800d0cb201420c3c187158e08145644187958e061c1b242bd8dde0b6c5bd82570e1247a48758313057a0cdc50d82b50e82079c2fa9268830f2ae45648a99062a0cdc115818715960a745608ab724ae3a421b2cac715722b2454c8abf0a1a1ba42ce9079093e0a1c56540fd8a862ada053c5330ede11c407e81010a3a1c247f68001185a14241b280a688631224218443b8a6610ea252c33d1579127e511845b1589126e5118445157907f6362825e808f0724023860282e7222c089831105ae07f40b944898f66222a243c465015a414a242d1410355120e0bd8e9683fb1bd450d81fd2225120622b853888ef134c5d6446f8a1a0e6a218c3150861114e183923888631bd4445923d0f810ee6183850d0ff50e4e1918511072608d426984510771104629585111876120c70782350d9215f441f8457088a43ec3ca92110bf61c142d486b50cae1f1445a896f0a610c0616d86ef06023bd43b1875d04ae49b21dcc3090a4e0ce461d8483107e43ec2be8fdf0f2a1c1c24043b781ee4b1a162c7b70a3e0e62137d2811f1102e629987e30e46) (ReplayFast.packedGroup 6 0x2d7c56482dd00a20214392816f081a0312028c10d00de057426b86c900a105be19787251705057616e810d15e601bc16784d702ce2c5409a8107013a086a062c0c105e2055a05bc2b516762ca487a84df168215e455f40a7804600f40fa830708fe1434053814702ba05bc367888d018a115447588ed10d21f6c29e833b05be0d2c57382c10e4602da0b7c1f5060e461c5ab8b3316be0fb426f833b0e460b0456480b70201057601180a7028e07d4183850d230e14840d780ef0a7a1fec2698101063a0c8426a82d515922d7c392832d081a03047ff818f056e0bc4962414795b22b4c1b18adc814f07d4011803d060e14348c38521014e02f41a7805f06961fec1a3829c817b0c6c2868307035e03bc29e87fb1126226c17388190fb60b7c05e819701ee099c7e440bd8d9209a41c5807c814f2b6456980a709be02f201ec1f5060e28dc0488a2f21ea00f451e8a3b14720bbc2bc8a3108de288a09ac5f505ba48a2062c023026a051c0ae88eb0d9e21a40628c3a82bb2b6456983910821051e59d8b2907222afa09ac02302de1dec11586cf15b104965138b7d01950216092808482430a7c19c411595b22b7c1f784108227111440640ed863e03b414d40b5954a2af405a8ae6820b0b54094814681e31c9401740ed96aa2d5c10b8aee81cf085c57240c58642129414d40bd8af2104205bc12d1ffd029e56c8ad31536227456f402f85aa103419583ab005d025e784826d21a5003e288852709ae003c14485368117211c26b87fc80eb1144213405d8e6a0112025c323079101161688ffe80873a44878839c806b110c32480b68013134c004402384c2008c0ae8527008a010c2858511006a36445588e1f097247e4875818d162a2c1c26b806e806b010c28685110a16011401180fd037e0e643db804b021605ac18c82bd015e059c01a8afc80970af4553404380ba098402282db0046057429380fd008641e402584d709a601d48ad8709031a059c0578035160e05fc581407595fa28c45878b3f064230ec26d86c90ace2cea025c1d50a76224c44d881911c61f6c1288b07061e49c441a86c915f2406c29083130216455a021c2610046017402282db02ba149c25480fd00960c4c08580750a7606ac29e84d7086a010c8ad90eb0e1246e41808167015e11cc3df803501e22bdc07387428087135c0218afd16822c3c59f83211fbe30ec2f7834280eb2244449889b21f6238c3ed8251160e2c249388e910d920704570404b80ba0114130802302ba03f4025810b02d62dcc18c80af02ce00d457e84d30341010e25484d3042a2d0459f822b0c1e192c194830f0085017602282610046057429380fd14422a7c190805d156641e455883090fd212342698aad031a2a9a02ec261004603f454f8a21008a05741f48aad07262dcc558404584c2008c0ae852701fa011402e8709015e2abc5ad8a39160a0754288830f118a05fc19080a70ff501760228a1b0c12008c07e8709015e2abc1b58b04808b0984011815d0a4e12a407e80451d9a12e429d889b0fb620bc5824045836a0114130802302ba12a4766852701fa14ec44a889b0fd61f6c1288a29021605ac05780c515f50116130802302ba03f45538a21021605ac0d580af112a1fac0628aa4806b09448c784528047008c01a804501160172022c2db04920dbc38491b924923b4423982f7008901760118035009647a422085270dde044c04b807500de040426b81f50a7a144470f8051a3ea2c5201ac023022601445578b0500ba03bc293803500462bc451c8b5b063e481c26d880d014f2c8c5aa845700822c4a037c10107f628ec2128b5680bb01741248023160a00d40f08aaf08e20b5c089851d0e123e4408292310dee1b8c70f85f3014e019c3de81790d5e0d2c1cf405d960a00d40f08aaf0202008c23882d70226147438481052462387c05381f506f1014618982d7022a0014426404b893a0af201ac0230e121bd408982d702f6475c14582f704ae00d4218804b04ed00d601182d723ae1bd4089828b02f61c2488982f71436222c3e0813500ee067c0e58f251da100b618f8af28047017403784b90116008c05e8121005a03bc2938035035614f429d8a31167e2ba4222837b08c62d0201ac30701160b6c08583131126226c40c88e30fb605e40c484f502ae02bc92a82e7063e07a4579816701d900b602e82db011601bc0118121021601440bc80bd097217c4082802d147a28ec0ed8034805b08a419d884111c600b4143837e82f3034c1e44121817a008c02e806f0972022c5588aa714422a74184831f024203bc293842282430b6c0858051156617c40828c1f006902f6011805d00de12e4045810b00ea02f40778527020206ac20d853c8203224c44d88e30fb6495418f81dd15e502f6085805d011601bc011807509720b6c0288105019208a4420884711c621a429e852b06fd01d65588a21153a2ab422d831f0386203455980511551008e02e806f02422a7c57e8b0714520b6c085831306de17c4124807502f241a41e38af90a42055c05e80c1004604043648aff090a0ea2090c05d00de025e54f8b071452127c581406f96e601ba02ec05d09722c14085831305ae090c578831f012e2abc1e48ecd1cae03ba04bc05d05ae04141a2405d836a1db408a819901de149c766810b02d6148c58283130a76))))) (q (q (q (ReplayFast.packedGroup 6 0x17643944091800e36d451e8a310646108a020cad1163601bc5924035964a10dc599401d906a103c2bb8ad0800f001c54f8035000e008c05380a300f6010400e809111e60cec57d4041806a028c03d80a7000e03bc05c8041017a06b405b8bd0817b149c52d8a4f0a22135c29d40b981de06ac03d88f314aa0cec5f140a7806a001c011889311c6028c03d80b9014d0076299807b0ede01047c880a9187a00741b48f3307c2057a05ccacf160e0c2c44685110ef63f2c57e40a781de00d4051807b1126238c0038023159e2c1c185806f0a221dec57e8b050d921b2c08680410f6a128c57b8e0b09ae3f1c787816902c9028e0038091014609ec05340a3814600d4003834f00be2c12051c00701de149c04880a3014d02d6392838e814f2c0c26d8b06814702440038035160a15e43d8824d01aa04447474035800e2a7c0038023006a28a405180a7016902de222833b09ba14fc47984d700822f5a05acb0709ba2bea053ca291126238c44890fb0a422b3c5838511111a49c457e86c9160a04340208f910942128c57b8aff08d60d4422b817d05aa029c1bb8afa814f135c44a8863112221e425a8b61077d028e01a8295000e2c1204bc2d1078100d6048800716062c1483484db160e116c58482b515fa143429e83e911222ae487d803501de0d3c2de832715c21cac1c74035a0d20ad457e850d0a7a224c44890fb06362c243b48521095211b4269817d065616f417487f107b60b5457e850d0eda2c2457d8535006a4a8c28487050c120eac26186d908f9024651480078122001c55740918146029c1778091000e2ac404b84dd1549025e00380a3014e0bbc55880231536024408688931136238c3ed840f073a1b2454e8f9123ea128c0b08aa91542119c705821909ae025c00140a7800e2abc05380910146001c15a80230dfa2acc558852b0646144429e848d08ae2ab40208aa0814f001c55780a3000e0ad444d87db1566383c55840a3800e024405180a711361f6c44988e300462a6c5538305111a0d245588a99002e2aba051c0070122028c053caa70a1a0d92051c091000e224c471802315362a9c5598aaf060a1434446852b064612345588295155902460038a208117110c540407b86360b1a037c143035500f603781aa801f1434077925b0356134c3f488930646238c4468b5e800f008c01e8007001e28e403d8b3d0082022c22284571619022e003800f011600f4003800f1472008c1838adb012201ec59e8041021a2d6c5988c2f058a13743fd889311360c7c14f88e30fb62bc43bd82df092209ac077824906ee04c477340918056022e2888b5a80f71434113806f9126238c56d888d16b5003e003803d06360b1c51c806f001e001c01e831b058e28e40378307167a0434020816b015e2d741918339107e211442390fb0fd621a490883eb01c214fc38280c700f603bc1a784cd201a19142098249047901ee26b8b1280df00fc2228b30807f1434015c28716b9001e01e8295007e0174003800f888a115c59480411619001e011803d052a00fc037805d060e001c3da800f0482003418e865901b212e40158b28801f0a540d780ef001e144425c804102c22c5457984d70145003e18387fb06420c7c0078abf00c3058455b400f8f6a19848dd871b0e4201842034007804600f414a803f00de017418385210696001c077800f09ce13a428884b916be06fc086804108e243fc0548323159215fc11086db1c160ce4579883f049e43ec407921103a60b742f8870503221d82007c34b060e0a1c3fd8b4101a601042bf4007852a0c1c003851109722d7c0208323162a022c19c4007852a0c1c01182870a7a1fec5a08b5f1126226c0bc829d021a010447187db05aa2c5c3bd82df001e135c3648269000e09ba037cadd0a22014202ec0230a1a014402e844516661b3c22a81c51fd62b9c1908b351f62126a02ec0230a1a0144183828700ba01bc3da843b0a8a090418e87fb09da13bc29480b480df14341a5858916bd017628681af01de1fec2698321063e13545648af31f622d7a028c30715a614a422282870ff62b7c190831f08223ec4566403f852a0c1c0118091144a28ec288803f1462043402080cb0a7a224c44d88e30fb61dec128839d0d92288c51384a304920b742f8818f1c16072201fc51101221b3c446845511d623b443487db0a7a09440928a22807b014401e839516b500f6028803d060e017401f80ef00de099459d82651652137c55f80d1167901be3e0901d00de2ca45a090f5167501be08680a9082a05aa01fc31b014e2d5459e8b31021a43d426f816b16ba2b1c074832f037201bc21584d71626041c1ae91f522b20f4c060803f09fa0d32037c10d02d60c6c20182c105862bc4042807b081a030202ec05103ea0c1c286918700de0d3c0538b5d016e226c3ed82df00ba048205bc50d05950176161805d15e1029e0118ada80df008c02881f50a4202f456d4051807a07d418380a7016e0144037823501721dbc29983a5018b02a41648c3d06d20f8424740b98696136c5ac406f96ae2cfc59990f508e2137c5af80b915910146183803d014e02dc0fa81af01de0144288823509b6203429e8b5905362cec4498101021a238c04282d50e4a10b43bd840d0c121b240608e6680a306bc0118307016e051c2908b57167e2ccc87a810d09be) (ReplayFast.packedGroup 6 0x123444d8ac7063e1f6c57882df05820482045c15901d601ec08d8b5502be116c045415f800e20e496386c901ee065c59e415981d60564003841716a9057620b800682b304f407784b70ce60224448889b0fb62c1418284b706720ba41758b23167a09f4598415585d610f20a8c29715f504a616883ab094e04a482041478446001a09ec001000d03ae003800101de2d6c0378b3d1472001c5ad830d000203bc037813d028e054418b8511021a45740a187c3011203ac449889b08ca238c3ed8f0d0ef609ac16f414383b20cbc0a1415184462cf20a3c31703b20cbc00080ef00de149c5f4822322ba2f7c2578bf1028719841238076827b2c145ad8007000203bc037829f167a088c51c813189f62c8a092cbe1044623ca044c52701110486950818f02a9046e17c8006821f035406484651d7e133c51b4107831a2bf43b3889114522bec06a811107ba324421e406b90da0c9427883ca80ab17bc22e806b06ba041c1e88073018238f402a926e82030b7461440dda03a0c6c2328467245a037401f87210bbe1d8207cc247224d034e3918760801b003432c82d90a6617bc2f2834101a503ce16a815881db238c21640e9967e06ac5a440e7958a03e455d40e1963603e459d40d984620e6a069c72301420032068c60d05863e12062c76f0a660312020c5df0081032e269823e817b081415e40b98a2a07da03ac0750841025e169816e811b1edc11d405b8e3a0f3a025c1e3000d00ce07981fc803b0c5c96381570a3a3984104400f84be0232003c007001e2c12003c00f153e003c003801d006602b413980b1145100ce019800f160d00e6293855c806700cc077805d00710106393813c807f05040b54039800e003c00e80390a1e2c0c584861125462bea019c01d001e00cc24e8f990c12143c5148afd016206ac44988651f5e2bea019c5270636007400780070066043437387cd02d6128c30480af06a2143c5148b0308a2054419e4039802e1ec412684868067008c026801d001e2b3c5148afd16060c2c05884510356134c30883a7112222542c18ab921f61f5c04180170d0205f42e58096803b003c0038af8801f003c557800f0472003c0038aa3144211440118a9b060a143c29e889b0fb60e741a48a9d15320ed455980171f622ac407c8aac801f0074020803300820074287800f060e148c18d804b147202c4228828701722104422884710ca1fac43480e101ca14fc29e805b09d60fdc1f986090c260ecc8a280390f6600fa05cc121021e2d72025ca390aea2d52022c84710d2060c5174041803a003c020804b017209441ce80bd025a1cac0228ac9240e288a05ecaf3240e289a05cc841108e238c434883503062cca025c01d001e012c02f8307017a02e41c340bd80be1cac022829d24aa02e6423886900a3060c51783811669012e011804d001e0074020850f023604b416e83e7026604e417681f500960e741508847030a21a40e681c70a7e14f42fa824d0a5613fc00b857516b1012e513857515dd01062878023144a15d40288ad8803b008c003800f0096387c5688b25145a00747c880410d92124422a8ae4803b0074475886909ba2c62031c28d0f62081a02ec2dd07cd012e0078007164628b4025804106ae164a025c493051a2aec3228299163101065168b27016e0a1a007c00f01720174019c31516b500ae1908ac8801f00ac0778527021a05ac057831b0172143c02e851d001e001c0118adb0096032c01987b3203a18241b5804108a2288a025c7750526018c05e889b0fb6012a019c16b185a0c6c06587b300663b441e140cb860e02f4449889b10321f6c92a839d05ce289c2b88aee817b149c8ed8b548173001c02e8b22816f111458c405d81de003c015803d000e387c183852700ba02dc05c9207051e288a05cca3b159211441cd40b78046003c015852700ba02dc01e800701723ec405e920703b6156a05ece1f060e00d41f28af2817302e42579207146d02e65ab8575147502de01e8add03522b4a02ec527001e00ac01e80071c3e0c1c592805d055e3e0c61d87e916421b2426b87b5252a2c2a02ec00f005600f40038b250a4e28b426d8b211f622c642048112807b0c6c19b402b81de008c003800f00562c8c76685930a4e14ec449889b11c61f6c00e805d007a2cfa02ec0230a460c6c56d839d0097094451c8ac715e249542ba840501d900ae003800f004600ac07780070b26008c293804b00ba114451280a7946201bc51d405d8a7a156c4498a3b167e238c2ba805d050102465ab8b3b00de2b62025c527000e164c3d8901d0c12005c1de8041860e14f43fd889305ce0c8440c81ef0162288a015cad1163a2c6c02081ab11361f6c128839d01ce2aea007c007009603bc007809100560c8c92a884710d20d7a015cb270a1e00aa048c0910646495441f8845108e43ec3eb88691d2248441c081ad0e0a2b9458582d5014e387c20c8b24814f0c6c24e86e7234a2c843af845b034d024659392070aea2d7c24e8b58801f012c003802301de496c2c98091164e003c015c451005502462c9830706460a1c3f484512505003e2c980ef24b60c1c5938adf168202c42ba84510356003c5ac87fb11263e641738fac8097496c0488007145a28f41918a390096127412d8a3a809728dc02591da812303bc92d83070121028e16a87b700ca)) (q (ReplayFast.packedGroup 6 0x92044c007001206ec6da8075060a03248c34075805628f201cc2c30171008629583230295002600480211592104400382f900de2afc511802b1596051c55c803915750086003800900420acc563403988a208d2019c121159d002603a83290072008400382f9011214440048147011600cc01682348067001c18b915d015e04340a3832915f211441c091d1112a1c3c3f58ae101ca021404180328013022400382f907420234963882501ee2ca40048ad2811b14ac3b4808d011e06ac44d87db041a06ac44988e3112243ec03784d308da14440038317005605f457c8acf05aa042c7ca86c90ef61ddc06582e306e1023e58d838111361f6c1068afc811b0ca4045c13116090226003802b037e0e841598b3080eb00e4015800705f202245a08147164e2c24228829d101a01d2044c00705f200ac0d5889b0fb6022403ac007004219cc015858716b900e60158a3d0652008401c8a31028e00ac51e8a29145a0cfc5174039800e0be40158a3d007228ec2888a39062e06ac269806f112619bc51288e30e1e042c16d8a271f2a0ffc5144039856628e201ac451076900ce08284a6804300ac019802102c5008e00382f9104a0242010c023028e0082011c11b004200cc01a802301fa01d401c84b907d101d607e802b168206ac44d87db008a02245af4035806600d403a84b907d21044564806f157d01d60198021006a001c01cc45b10721b2401c8abf076e065a01cc3e90742143459440358a4e00ac5658b4115be143426980390341008601a802b027a496c0198021164e2b2c03a850f23b6226c3ed808b02e6001a010c08d07d2008470f408d88222aec28780391571008628d802b0042182418d87cd055501d60158adf164e143c01c8b08806b00ac09e925b0066164c19e8891113643ec3ed803501fa0fa403a808b830e02261068b0880eb00ac0198593027a496c19e889121f6226c3ed803501fa0fa4022c023005608145ae4035805604542c98039006a3e5c55c403980560a740a5403580562b2c5848305069100ce08d802b249628dc5118a3d1f2e23dc43481ab1462047c0a38a2c805700d4011831100661dbc015832f0cc2158c31481d9048e03e430e8077011e16942e2827504e100ae01a8023104a00e402283090a2200ac2088321006a008c17c8527005a1fea022c02b082200e4190803500460be42938001006601148e3818d164a387c91a8b3f01d21fa4236889105ca0b8c41d83dd1665011620b8b5a807300d40118825006a008c17c8527006600e42888b05031a03ac57c8afd09a6041a01cc035004600cc58291c7160d00d601a8045000e00cc2b5803905f2149c01582a9062e050c24c915d0c121be423b853b112603b456e4061862e129c88e4045800e00e417c802b082200d4030802b06420112030c02b1449011656e811315a500e620b80338072008c3b78033065e3a6c15c8022807300ac56c8007007200d401981d900560be4293803d144a2b7422d830922aa18242a5403d95a20f7c56e40398066005c0158ada806b00ac5674033805600cc00382f9006a00e4412802b0066104400382f9006a00f419085ab101a2d5c26f8b32807b149c1908a3b0a220c240fa87fa806b00ac0038035006610443d88355054e043c56984df144900e62088321144a2b741e68ad8806b00ac0198411147212045aa40338066046c29380350056001c0928b031452116c29e889110da10440a88af8806b022c582403380562b3c4128006805b00f40ed402b800e00ac288802d006a00e41828089044615ac17c8527006600f429e889b0fb60e741a48060807b114405b4033806a088c044802d007228b40b08a27008a0e72015c007005a022401a803d00720c14111856b05f200ac2938e1f147603ec592402d800e022401a8039060a098400083170446045c0778527019200b4288853d1126226c47187db0ef61b241a4915d01ce02ec469842f01e200ca016c035062e000407785270446045c044803d00720c145ab8e1f14760364246915d159200b405d80f0806b04f40038089007202b43da80ef011a15ac06a8035258e030c0a0813f01e601d40378a3115d20b0c84240759476092c6ca4035811215ac0468527060a1be401a806f00ea14f444d87db06922afa01ac089011a1be42b58305006a00ac3fd40ad81de02d4003806f0a22022405680dd0a4e00e41828261062e4b1c061810901fe0504099809114622ca40fa848d09be455418f8abf0c12057457440b5800e022407780ad01ba149c01c8305258e04cc5ab84b9147607d41cd848d159202d401640ad800e149c01c8305015a044403780e08223032413080910a4e1be429e8891060a28ec5998b25167e12341ee82e902a9040606382be815b02243d88523026e1c840804039827a057c0ac8089007a001c11180390ad62c0a01cc039015a001c092853d1126238c04480d5160628a43da8111160e3afc186877b08c21b2494a415f80720564044803d000e088c58384af15f10566044808b02b1057688e872503260aea0acc13d01de2c1c090c06f15f903ae09e80ef035614f452a845117b5022e04580dd86aa001a045c01701aa1ec40568a2902223afc0ae80dc8113022c0a380eb000e105c5aa80eb01162c14003841704b228e4044850f164502262a0813d01de149c18280890736) (q (ReplayFast.packedGroup 6 0x4dc00781cb005e0462007c523026e0064159876d062e4494101800f0ea61d4411781ce80730acc2338069006b00ac0044025800e03bc010809b075a07c4266805f0a4600641ab82b3070604dc0128751005e19b40dd804f08ca4862012c09b075a13341c18c1b0a460064101805b08f60bf42538359004900be36c877f240600c2016c001005d00ae0008ac3163e2d4c25e8b2c800f0004016800115ae000401e8021000a00d41868007001200ac01c82a9246e2bb455582c30346011c0e88b390d922d4c086812309fa062201cc051000215ac0218b52805700043ba80070426151c0159237007225245a68aed1556093c161839d0c1e068c023883f108a07ac59c86c90d9a1b2c41687d703ae043425188d323ea0d9c27e84731622033c22c814f0cfe1a0438285a1054a0a8c280811d1db900e6000802b04464b1c07b8aed00722ce2015c001061a48dc5a68aed00562c7a01ec021000e012c01e82a9008900f60038021009600d4004805106560c5c0ec854f0079012e000802105aa001c00280350eea012c0048547065a1c9420680c100aa2d345558b2d088e019c446806a80cf0004307832d05aa1c9420680c111d2206c3eb86810b96019c28a806b812e2ce4178915c80cf183c39282d51f060b9c70a818f071e059c271405580021dd42a38725258e04cc1c7404b8002008416a8007000a00d43ba80090a8e0cb4392840d08ca012c028c00115562c7c7048b2c809700041958775062e0764253854f22ba2d3458f8b2d1672305428b860d0a5a0f7423687f31aba4b343678d62808f0c3419a81a509d20792022c52105aa09241b78f2b031e17c488180c10392011c04c8e0b24c202ac20f403da542063c0a48066806b00045a88001007a001401a804380862bb201ec001006a0014010803d01462aac5a68001113a2cb201ec001000e00d4002832300420fd40dd8b2d163e2d340808448806b00040108b510002001c00b8b52805f08cc00d4007800e00bc019c001005b00b451a402f80022b5a016c00103d900ae28b80d0800f0004010802b1586001451a802d000e0c343b3802f155607547ec8b1f00aa2c443ec8001146a05845768b2d073a0334035883e805f00045618a35062e088c8ae8b1f015e083442287eb243a2cb2016c005000e00ac000821f15862d34000820d02e2210458f82231556098c199402b800a001c013c001043e4b7c59c4023849612aa010c001169d001e0008ac300022d440008007000a00240108b4f052a0acc8f7402180022d4c20b807b0f662aac58f901d0162182480b881d107a2d3c24e8b39165a144c7d74009800228d2003c00700022d42003c00700022b0a003c001000a0c14003852f08022d32003c00116a628d400d87b1169d00165808001805e00240038045004e00040a38825055206ec25c802308b6008411a8adc8003009c08d804b0002387c0158005005a19cc019845107262c92019c67306464744387839315e500b670f83230a4e16ac8e8853d0e1e224c5798ae515de238c1cb40058056009c08d8009000e000429381d9062e012c0028add007a0e4a015c0270236001c0008e1f008600ac01a8ae480570c8c004802d00650006003800100560144287859321b62b42028c00700560acc0288001004e0c8c2c7806e8057014400080270646001c01585ab00de143c2c98ad1017a10a2037c007023647443878af1040a2b32028c0010eda009c1918009000e21ec568850f08a200ce24b86452541000601383230236149c0048007008600045728af10a1e0fd40a58aee8003148c003800100120cac019823305620c0c950837d025100ce01383050b560ed42878b2121ea2c62013c0070236009c0288147104a00cc58340518012001c08d805100e2076418b8acf000b042c166884d000a0ec2028c02700a2046c037807180562be40be840b070101be13080070012091c0ec831702360cac5838033160a04348ae80850116129a028c009000e01d408d852703b20c5c01585ab0a7a2c0c57c8b071122224c257860d21f6238c567877702fa0b3436480d6804f001c00481bb0012001c03a8523062e014401382b106062be42cc80bb08a201c403740518b56014203ac50f15f101be08d8527005614f444890fb02f9014608d852700562c0c57c8afb00a2143c448889321f621b420e40458012001c08d802b008a2c9c0a3882503762d0456f806f16bd011608d85270012001c0ec8317005e00ac28784510a7a224c44d88e30fb62c240228b5f085a442c1cb86090d922d6424c82470176082c03a81ff15bd01d60048007062e046c015839d00de2bd45a08071021a166c25140458056001c02282b316b901160158009000e046c2878527005e114429e8b0911361f6c448886d16b2011456f8305070e091459a4015804a0054024407183b20cac2a78067048e0764195854f01f2066c107806d041500be51c8009000e046c017807100ea28a41918a25147620940438511144e1c3c01691d080e3001c0178205144900be03a8089023628a41918043011a051c74a8a27000e0c5c8ae80bb022e04340a3851d001207641958085005e0094382810523a201c404a824706b50236053811a811701c4082408984c20024003831707ea148c0dd8a2901121b9c086915d022e1f3425180bb11a609e476f8475026a) (ReplayFast.packedGroup 5 0x8c007800701de008418b80130012151c0058247002a04ec09c8127094e01842d280db0c3a1a6434e819c802b040c266400b8002003c002800701de008400980090a8e0c5c0058133024e129c0ab84f906da0122005c00701de004c0f88043258e002a009c001000a008c007800701de0084009812b03e20d840048547002a0dbc0054015862e482c06182230c5e107c84391750b1a1d7a005c035000b008c00380ef00420c5c2998723004a001400a813b027204cc09392c7094e45740ab84f709f2131c024800b01421f8a005c8ad02ea015c00581cc800b001c0778021000a00363da800d05ba034a002c001001e001c0778021004a1c8c299812b099a132c952842f00e60d840f8876f0046119c0028059029a16e45a68b1f165a2b0c21c8b50804b1c8c299812d05ea45e403f8014804700040078021062e001c0778023004a00a438e80310012151c12380df093201840a68037024e239a01bc1d905ee0b7404e82e104ed00c60958385010100a600080250046003c00380ef00420c5c60d8029027604e409384a70012151c12385ef0932036c34e87608053000400380ef1836009401181d9001e0c5c26681f106c20e0c0218157044a129c17b825d0012151c123806d0b5e01da012c023000e03bc010831700f214cc3918c1b002a04b409d81270165008e00380ef004604b4010813b062e003c012803d066200dc0998127094e055c27a80388047001c07783170042003c012803d00621cac393871d0662012c2f7805300b60154011831722ba19c42ab82dd0051016e18b810901fe010c283822c80a7001c07780210e560cc401b85ef0e3a1c9c05f814d044a03d417f8053004601563a6927e80a7053406180bf02a6001c07780210bde1c9c33888610aae213c02980551f221d2493f405586e62ecc01440538bde0c5c3a28693092a3e442d94037862e13dc23c8037030100c600380ef062e00840078025007a005426681f106c213f41c1804302ae02fc0978225094e03d40d8825d009601b40298607029200c2029c00701de00842668383062e0d840ab80bf258e19c42ab805301520f1402c40538bde0dcc38087c50eb2051424a83d880970004022c5470011010e08480ff009100f600f8c1b070a0254395833102b60b742fa817707ae0f54052859723d50096007800701de008418b85330e46306c0128015027604cc09384a702ae13dc01cc4f9036e01240ba82fa802b132c0f8836108f20052012c72303f612441c6843b0439003e00380ef0042026c1d6835700be13340f8802500a615fc01c81d9001e2ff480681cb044a0dd2007c5230032007c1c4807f00e6)))) (q (q (ReplayFast.packedGroup 4 0x10403240138586011a008c00100a22d42007c3a301c6003c21983af2151003e1dd90ec801700045a9400980022d9a002c001000e03bc0108317000a004c0058723075a00242a380df09320dbc768400b80260764002800701de008418b800b001e091c00a813b027204cc09384a700c2062c0ab801d0c3a13dc27a8011098d0056123816d000e03bc00581d9062e13341b082831da201848ae85a50316055c30e8e61028204fc008c09f0be20a440ca869d07b1003e0008021000a004c00380ef0016003c02281d9062e001c077832f0ad61f8c1418ed11d16198c0fc823700c2062c17a86390a420802007c00701de0084002800b0026076406383170a46026c1598357002e06ec26681f108ca013c1418ed102ae00fc09f8015005a003c89b8291226615842bd825f0efe0042007c5230032026c17a832b03e608dc256800e802b000452b8a8f14e229f454686bf0891004e06a8004801f00bc101400b82560f8a002c00100420c5c00380ef001e0014005871d0012151c06f8013002a0764123849900c2053409388e705ee131413b40158026002c00380ef00421cac002833100b60024963802a80270004010800f000a00242a3836f00420b74000800b00420c5c00f800701de0014395833102b6003c004854701260b82005c001000a) (ReplayFast.packedGroup 3 0x16741f38755028a1184007400b8002298c5388353147e001c077846900c62a34547844b0c22117c85390a3213e21143bf87d70366069c0074003800e03bc010805d0002013c00a8005009a0084234801b00162db45cd8be717a62fbc5ee835308b2184416e90730006428c134877f2149002e002800701de008402780150012002c000813f02d602bc041800900c61afc19c88450fd603942268c151841002e00380ef08d2000403186bf067215fc000801b009e20fc87d800b002e182403e8751001e301c1088bfa802f2104432800115562ce45888b4d163e02c41564015800e03bc0108015013a119489b40158f6e)) (q (ReplayFast.packedGroup 2 0x40048003004200142a38aab15ae2d4459c8b4d165a009c28a888d088e019c91b8f8280130004010800701de000c1a7805f052a0014580800100122d4c9618b4c800700040108005000e03bc00183570015000e0008003000a002e0088a348007000400380ef0042001402780150006295c5318a850016) (q (ReplayFast.packedGroup 1 0x84002800701de002c0868f91018a497436486bf0afe2aac56b8b5100262bb2005c009000e03bc010800b001a00045a98ad716a22ce4367803a8017) (ReplayFast.packedGroup 0 0xcc0008a3500022c0400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34291 : (runProg 6 (evenMask 217) (s34291,get4 s34291 0) p34291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,Z7603,(R u1 Z3 1)⟩,⟨Z1137,Z4680,Z1137,Z1137⟩,⟨Z1957,(R Z5776 u60 60),Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R Z6931 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z139,Z3730,(R Z7711 u64 64),Z139⟩,⟨Z1350,(R (R (R Z4880 u60 60) u72 72) u103 103),Z1350,Z1350⟩,⟨Z2144,Z6104,Z2144,Z2144⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7107 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R Z7256 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z928,(R Z4458 u60 60),Z928,Z928⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6676,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3196,(R Z7500 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7636 u24 24) u108 108),(R u65 Z26 65)⟩,⟨Z1175,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1175,Z1175⟩,⟨Z1976,(R Z5807 u112 112),Z1976,Z1976⟩,⟨Z2769,(R Z6991 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7742,(R u1 Z195 1)⟩,⟨Z1381,(R (R Z5212 u15 15) u79 79),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6192,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2882,(R Z7130 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4194 u15 15) u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6508 u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3030,(R Z7313 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4514 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z5613,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6770,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3254,(R Z7524 u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7656 u24 24),(R u1 Z43 1)⟩,⟨Z1199,(R (R Z4818 u72 72) u103 103),Z1199,Z1199⟩,⟨Z2037,Z5910,Z2037,Z2037⟩,⟨Z2785,Z7047,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z291 78),Z3830,(R Z7776 u108 108),(R u78 Z291 78)⟩,⟨Z1413,(R (R Z5229 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2233,Z6260,Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5297 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6556,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3050,(R Z7333 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4591 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1845,(R (R Z5684 u60 60) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R Z6838 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7545 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7677 u24 24) u64 64),(R u1 Z92 1)⟩,⟨Z1307,(R Z4862 u72 72),Z1307,Z1307⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6012,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2822,Z7086,Z2822,Z2822⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3873,(R (R Z7822 u64 64) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6380,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2979,Z7218,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4251 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,(R Z5426 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z6616,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3103 u108 108),Z7365,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4635 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5723 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2663 84),Z6859,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3355,Z7580,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7607,(R u1 Z9 1)⟩,⟨Z1142,Z4688,Z1142,Z1142⟩,⟨Z1963,(R Z5782 u112 112),Z1963,Z1963⟩,⟨Z2734,Z6950,Z2734,Z2734⟩⟩,⟨⟨(R Z163 u12 12),Z3737,(R Z7726 u64 64),(R Z163 u12 12)⟩,⟨Z1355,(R Z4887 u72 72),Z1355,Z1355⟩,⟨Z2152,(R Z6124 u24 24),Z2152,Z2152⟩,⟨Z2870,(R (R Z7111 u24 24) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4009 u72 72),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1504 29),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6460 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3012,(R Z7265 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z958 u20 20),Z4476,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1811,Z5531,Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R Z6700 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3207,(R (R Z7505 u24 24) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7643 u24 24),(R u65 Z30 65)⟩,⟨Z1180,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),Z1180,Z1180⟩,⟨Z1989,(R (R Z5818 u103 103) u112 112),Z1989,Z1989⟩,⟨Z2773,Z7014,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7748 u108 108),(R u65 Z232 65)⟩,⟨Z1395,(R (R Z5216 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2189,(R Z6208 u108 108),Z2189,Z2189⟩,⟨Z2886,Z7137,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4202 u15 15) u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3034,(R Z7320 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4532 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,Z5618,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6797,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3259,(R Z7532 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7661 u24 24),(R u65 Z65 65)⟩,⟨(R u84 Z1234 84),(R Z4836 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨Z2795,Z7058,Z2795,Z2795⟩⟩,⟨⟨Z303,Z3845,(R Z7786 u64 64),Z303⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5233 u15 15) u79 79),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6276,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,Z7168,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4233 u15 15) u79 79) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5301 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),Z6572,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3082,(R Z7337 u24 24),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4604 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1854,(R Z5698 u112 112),Z1854,Z1854⟩,⟨Z2626,Z6842,Z2626,Z2626⟩,⟨Z3319,Z7555,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7683 u24 24),(R u1 Z102 1)⟩,⟨Z1322,(R Z4866 u72 72),Z1322,Z1322⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z6028 u64 64),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2835,Z7093,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z7835,(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z6396,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R Z7230 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z900,(R Z4350 u112 112),Z900,Z900⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6628 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7370 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4648 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1930,(R (R Z5735 u60 60) u96 96),Z1930,Z1930⟩,⟨Z2668,(R Z6864 u108 108),Z2668,Z2668⟩,⟨Z3375,(R Z7590 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7611 u64 64),(R u1 Z18 1)⟩,⟨Z1146,(R Z4696 u112 112),Z1146,Z1146⟩,⟨Z1967,(R Z5789 u103 103),Z1967,Z1967⟩,⟨Z2750,(R Z6958 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3758,(R Z7734 u108 108),(R (R Z167 u12 12) u20 20)⟩,⟨Z1359,(R (R Z4898 u60 60) u72 72),Z1359,Z1359⟩,⟨Z2158,(R Z6141 u108 108),Z2158,Z2158⟩,⟨Z2874,Z7118,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z500 76),(R Z4023 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R Z6476 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3020 u60 60),Z7285,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4492,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,(R Z5577 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z6719 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3232 u64 64),Z7512,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7647 u24 24),Z35⟩,⟨Z1184,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1184,Z1184⟩,⟨Z2000,(R Z5843 u112 112),Z2000,Z2000⟩,⟨Z2777,(R Z7030 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z263,Z3813,(R (R Z7753 u64 64) u108 108),Z263⟩,⟨Z1404,(R (R Z5220 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2203,Z6224,Z2203,Z2203⟩,⟨Z2892,Z7141,Z2892,Z2892⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R (R Z5289 u15 15) u60 60) u79 79) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u45 Z2396 45),Z6537,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3042,(R Z7325 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1025 84),Z4561,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1832,(R Z5643 u112 112),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z6817 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3291,Z7537,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7665 u24 24),(R u65 Z69 65)⟩,⟨(R u29 Z1267 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2045,Z5988,Z2045,Z2045⟩,⟨Z2803,Z7063,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3850,(R Z7797 u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z5238 u15 15) u79 79),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2241,(R Z6292 u64 64),Z2241,Z2241⟩,⟨(R Z2968 u60 60),Z7175,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4238 u15 15) u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1712,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z6588,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3089,(R Z7341 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4623 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1865 u108 108),(R (R Z5709 u96 96) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2651 u20 20),Z6850,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3325,(R Z7569 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7688,(R u65 Z117 65)⟩,⟨Z1330,(R (R Z4871 u72 72) u112 112),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R Z6056 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z7098,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z5255 u15 15) u60 60) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),Z6412,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R Z7234 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z907 u20 20),(R Z4392 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z5475,Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R Z6644 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7489 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4656 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R Z5747 u60 60) u96 96),Z1945,Z1945⟩,⟨(R u84 Z2672 84),(R (R Z6868 u64 64) u108 108),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3401,Z7595,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7631 u64 64),(R u65 Z22 65)⟩,⟨Z1167,(R Z4707 u112 112),Z1167,Z1167⟩,⟨Z1972,(R (R Z5793 u60 60) u103 103),Z1972,Z1972⟩,⟨Z2762,(R (R Z6975 u24 24) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3763,Z7738,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1368,(R (R Z5208 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨Z2878,Z7122,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z504 78),(R Z4034 u72 72),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1535 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3024 u60 60),Z7309,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z979,Z4500,Z979,Z979⟩,⟨Z1820,(R Z5598 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z6747 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3242,Z7520,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7652 u24 24),(R u1 Z39 1)⟩,⟨Z1195,(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79),Z1195,Z1195⟩,⟨Z2033,(R (R Z5863 u60 60) u112 112),Z2033,Z2033⟩,⟨Z2781,(R Z7041 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R Z272 u14 14),Z3823,(R Z7769 u108 108),(R Z272 u14 14)⟩,⟨Z1409,(R (R (R Z5224 u15 15) u79 79) u96 96),Z1409,Z1409⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨Z2916,Z7146,Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4218 u15 15) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5293 u15 15) u79 79) u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6543 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3046,Z7329,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1029 84),Z4575,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1836,(R Z5669 u60 60),Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3311 u112 112),Z7541,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R (R Z7669 u24 24) u108 108),Z88⟩,⟨(R u93 Z1292 93),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,(R Z6001 u108 108),Z2049,Z2049⟩,⟨Z2815,Z7082,Z2815,Z2815⟩⟩,⟨⟨Z354,Z3857,(R Z7807 u64 64),Z354⟩,⟨(R u84 Z1454 84),(R (R Z5243 u15 15) u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2253,Z6364,Z2253,Z2253⟩,⟨Z2973,Z7204,Z2973,Z2973⟩⟩,⟨⟨Z830,(R (R (R Z4244 u15 15) u60 60) u79 79),Z830,Z830⟩,⟨Z1736,(R (R Z5309 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R Z6604 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u108 108),(R Z7361 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4630 u103 103) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R (R Z5717 u96 96) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2659,(R Z6855 u64 64),Z2659,Z2659⟩,⟨Z3337,(R Z7574 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7697,(R u65 Z127 65)⟩,⟨Z1343,(R Z4875 u72 72),Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7102,Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3886,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2993,(R Z7247 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z923 84),Z4430,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1771,(R Z5496 u60 60),Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6660,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),Z7493,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1132,Z4671,Z1132,Z1132⟩,⟨Z1950,(R Z5762 u103 103),Z1950,Z1950⟩,⟨Z2681,(R Z6882 u64 64),Z2681,Z2681⟩,⟨Z3417,Z7599,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7604 u64 64),(R u1 Z5 1)⟩,⟨Z1139,(R Z4682 u60 60),Z1139,Z1139⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z141,Z3732,(R (R Z7717 u64 64) u108 108),Z141⟩,⟨Z1351,(R (R Z4882 u72 72) u103 103),Z1351,Z1351⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨Z2867,(R Z7108 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),(R Z6448 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,Z7257,Z2998,Z2998⟩⟩,⟨⟨Z934,(R Z4459 u60 60),Z934,Z934⟩,⟨Z1799,(R Z5527 u112 112),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3200,(R Z7501 u24 24),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7638 u24 24),(R u65 Z27 65)⟩,⟨Z1177,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1177,Z1177⟩,⟨Z1983,(R Z5811 u60 60),Z1983,Z1983⟩,⟨Z2770,(R Z7000 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7743,(R u1 Z200 1)⟩,⟨Z1382,(R (R Z5213 u15 15) u79 79),Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6196,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2883,Z7131,Z2883,Z2883⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4195 u15 15) u79 79),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1557 29),(R (R (R Z5282 u15 15) u60 60) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6512,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3031,Z7314,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4519 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,(R Z5614 u60 60),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6772 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3255,Z7525,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7658 u24 24),(R u1 Z44 1)⟩,⟨Z1200,(R (R Z4823 u60 60) u72 72),Z1200,Z1200⟩,⟨Z2038,Z5956,Z2038,Z2038⟩,⟨Z2786,Z7054,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z293 78),Z3832,(R Z7779 u108 108),(R u78 Z293 78)⟩,⟨Z1414,(R (R (R Z5230 u15 15) u79 79) u112 112),Z1414,Z1414⟩,⟨Z2234,Z6264,Z2234,Z2234⟩,⟨(R u113 Z2934 113),(R Z7162 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4226 u15 15) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,(R Z7334 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1034 84),Z4595,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6839,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7546 u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R Z7679 u24 24),(R u1 Z99 1)⟩,⟨Z1309,(R (R Z4863 u72 72) u112 112),Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z6016,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2828,Z7087,Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3874,(R Z7825 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6384,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,Z7219,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5433,Z1752,Z1752⟩,⟨(R u113 Z2513 113),Z6617,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3104 u108 108),Z7366,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z1095,(R Z4636 u103 103),Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R (R Z5725 u96 96) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2664 84),Z6861,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3357,(R Z7587 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,Z7608,(R u1 Z10 1)⟩,⟨Z1143,Z4692,Z1143,Z1143⟩,⟨Z1964,Z5784,Z1964,Z1964⟩,⟨Z2743,Z6951,Z2743,Z2743⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R Z7729 u64 64),(R Z164 u20 20)⟩,⟨Z1356,(R Z4888 u72 72),Z1356,Z1356⟩,⟨Z2153,Z6128,Z2153,Z2153⟩,⟨Z2871,(R Z7112 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4011 u72 72),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1505 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R Z6464 u24 24),Z2329,Z2329⟩,⟨Z3015,Z7269,Z3015,Z3015⟩⟩,⟨⟨(R Z959 u20 20),Z4486,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),Z5545,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z6704,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3208,(R Z7506 u24 24),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7644 u24 24),(R u65 Z31 65)⟩,⟨Z1181,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1181,Z1181⟩,⟨Z1996,(R (R Z5823 u103 103) u112 112),Z1996,Z1996⟩,⟨Z2774,(R Z7015 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7750 u108 108),(R u65 Z233 65)⟩,⟨Z1396,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1396,Z1396⟩,⟨Z2197,Z6212,Z2197,Z2197⟩,⟨Z2888,(R Z7138 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4203 u15 15) u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6528,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3035,Z7322,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4535 u96 96) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1829,(R (R Z5627 u103 103) u112 112),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6798,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3260,Z7533,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7662 u24 24),(R u65 Z66 65)⟩,⟨(R u84 Z1240 84),(R Z4837 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2042,Z5976,Z2042,Z2042⟩,⟨Z2796,Z7059,Z2796,Z2796⟩⟩,⟨⟨Z304,Z3847,Z7789,Z304⟩,⟨(R u84 Z1441 84),(R (R Z5234 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2238 u108 108),Z6280,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2953,(R Z7169 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5302 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6576 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3083,(R Z7338 u24 24),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1038 84),Z4606,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1856,Z5704,Z1856,Z1856⟩,⟨Z2628,(R Z6847 u64 64),Z2628,Z2628⟩,⟨Z3320,Z7559,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R (R Z7684 u24 24) u64 64),(R u1 Z103 1)⟩,⟨Z1323,(R Z4867 u72 72),Z1323,Z1323⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R Z2836 u103 103),(R Z7094 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z429,Z3878,Z7844,Z429⟩,⟨(R u29 Z1476 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R Z6400 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2986,(R (R Z7231 u24 24) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z904 u20 20),(R Z4352 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1759,(R Z5451 u60 60),Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R Z6632 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7376 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z1117 u24 24),Z4651,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,(R Z5736 u96 96),Z1936,Z1936⟩,⟨(R u84 Z2669 84),(R Z6865 u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7612 u108 108),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z4699 u60 60) u112 112),Z1148,Z1148⟩,⟨Z1968,(R Z5790 u103 103),Z1968,Z1968⟩,⟨Z2753,(R Z6970 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3759,Z7735,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1360,(R (R Z4901 u60 60) u72 72),Z1360,Z1360⟩,⟨Z2159,Z6148,Z2159,Z2159⟩,⟨Z2875,Z7119,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4030 u72 72) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R Z5274 u15 15) u60 60) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2334 45),(R Z6480 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3021 u60 60),(R Z7291 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4494 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1817 u103 103),Z5588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6730 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3234 u64 64),Z7513,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R Z7648 u24 24),(R u1 Z36 1)⟩,⟨Z1186,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1186,Z1186⟩,⟨Z2001,(R Z5853 u112 112),Z2001,Z2001⟩,⟨Z2778,(R Z7035 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z268 u14 14),Z3818,(R Z7758 u64 64),(R Z268 u14 14)⟩,⟨Z1406,(R (R Z5221 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2209,Z6228,Z2209,Z2209⟩,⟨Z2893,Z7143,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4211 u15 15) u79 79) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5290 u15 15) u79 79) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2420 109),Z6539,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,Z7326,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1026 84),Z4564,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1833,(R Z5645 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6818 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3292,(R Z7538 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R (R Z7666 u24 24) u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z5992,Z2046,Z2046⟩,⟨Z2807,Z7064,Z2807,Z2807⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3852,(R Z7800 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1448 84),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2243,Z6352,Z2243,Z2243⟩,⟨(R Z2969 u60 60),(R Z7176 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4239 u15 15) u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1723,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3091,(R (R Z7342 u24 24) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z1042,(R Z4624 u103 103),Z1042,Z1042⟩,⟨(R Z1866 u108 108),(R (R Z5712 u96 96) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6851,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3326,(R Z7570 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7689,(R u65 Z118 65)⟩,⟨Z1337,(R Z4872 u72 72),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7099,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,(R Z7235 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z920 84),(R Z4404 u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1763,(R Z5476 u112 112),Z1763,Z1763⟩,⟨Z2522,(R Z6648 u108 108),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7490,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1124,Z4660,Z1124,Z1124⟩,⟨Z1946,(R Z5753 u103 103),Z1946,Z1946⟩,⟨(R u84 Z2673 84),(R Z6873 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3410,(R Z7596 u64 64),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7633 u24 24),(R u65 Z23 65)⟩,⟨(R Z1170 u24 24),(R Z4708 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,(R Z5797 u112 112),Z1973,Z1973⟩,⟨Z2763,(R (R Z6981 u24 24) u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z182 76),Z3764,Z7739,(R u76 Z182 76)⟩,⟨Z1369,(R (R Z5209 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2182,Z6180,Z2182,Z2182⟩,⟨Z2879,Z7124,Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4035 u72 72),Z512,Z512⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5278 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2361 109),Z6496,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3026,Z7310,Z3026,Z3026⟩⟩,⟨⟨Z980,(R Z4504 u60 60),Z980,Z980⟩,⟨Z1821,(R (R Z5603 u96 96) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6757 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3244,(R Z7521 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7653 u24 24) u108 108),(R u1 Z40 1)⟩,⟨Z1196,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1196,Z1196⟩,⟨Z2034,(R Z5864 u112 112),Z2034,Z2034⟩,⟨Z2782,Z7043,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z281 78),Z3826,Z7770,(R u78 Z281 78)⟩,⟨Z1410,(R (R Z5226 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2230,(R Z6248 u24 24),Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z7148,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4219 u15 15) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5294 u15 15) u79 79),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6544 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3047,Z7330,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1030 84),Z4582,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,Z5670,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6830,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3312 u96 96),Z7542,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R (R Z7670 u24 24) u108 108),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,(R Z6003 u108 108),Z2050,Z2050⟩,⟨Z2817,(R Z7083 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z357,Z3861,Z7810,Z357⟩,⟨(R u76 Z1455 76),(R (R (R Z5244 u15 15) u60 60) u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2263 u60 60),Z6368,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2975,Z7206,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4246 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R (R Z5310 u15 15) u60 60) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3100,Z7362,Z3100,Z3100⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4631 u103 103) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5718 u96 96),Z1871,Z1871⟩,⟨Z2660,(R Z6856 u108 108),Z2660,Z2660⟩,⟨Z3339,(R Z7576 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R Z7698 u108 108),(R u65 Z128 65)⟩,⟨Z1347,(R (R Z4876 u72 72) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6092,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z7103,Z2852,Z2852⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3950,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5260 u15 15) u79 79) u96 96) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2994,Z7248,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z924 84),Z4443,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1786,(R Z5499 u112 112),Z1786,Z1786⟩,⟨(R u49 Z2526 49),Z6664,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z7494 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1133,Z4672,Z1133,Z1133⟩,⟨Z1951,(R (R Z5763 u103 103) u112 112),Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6887,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3418,Z7600,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7605 u108 108),(R u1 Z7 1)⟩,⟨Z1140,(R Z4683 u60 60),Z1140,Z1140⟩,⟨Z1961,Z5778,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z6948,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z148,Z3733,(R Z7722 u64 64),Z148⟩,⟨Z1353,(R (R Z4884 u72 72) u112 112),Z1353,Z1353⟩,⟨Z2150,Z6116,Z2150,Z2150⟩,⟨Z2868,(R Z7109 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z491 78),(R Z4002 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R Z6452 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7258 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z936,(R Z4470 u96 96),Z936,Z936⟩,⟨Z1800,Z5528,Z1800,Z1800⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3205,(R Z7503 u24 24),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7641 u24 24),(R u65 Z28 65)⟩,⟨Z1178,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1178,Z1178⟩,⟨Z1984,(R Z5815 u60 60),Z1984,Z1984⟩,⟨Z2771,(R Z7008 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7745,(R u65 Z221 65)⟩,⟨Z1383,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1383,Z1383⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨Z2884,Z7133,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4198 u15 15) u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6516,Z2382,Z2382⟩,⟨Z3032,Z7315,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4526 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6778 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3257,(R Z7530 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7659 u24 24) u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1228 84),(R (R Z4827 u72 72) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2039,Z5960,Z2039,Z2039⟩,⟨Z2787,Z7055,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z3837,(R Z7780 u108 108),(R Z296 u72 72)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5231 u15 15) u79 79),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2235,(R Z6268 u108 108),Z2235,Z2235⟩,⟨(R u113 Z2939 113),Z7165,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4227 u15 15) u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5299 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6564,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3079,(R Z7335 u24 24),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1035 84),Z4600,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,(R Z5695 u60 60),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3317,(R Z7550 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7680 u24 24),(R u1 Z100 1)⟩,⟨Z1316,(R Z4864 u72 72),Z1316,Z1316⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6020,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2831,(R Z7088 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3875,(R (R Z7831 u64 64) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6388,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z7221,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z5437,Z1753,Z1753⟩,⟨(R u113 Z2514 113),Z6620,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,Z7368,Z3105,Z3105⟩⟩,⟨⟨Z1102,(R (R Z4638 u60 60) u103 103),Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R (R Z5726 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2665,(R Z6862 u64 64),Z2665,Z2665⟩,⟨Z3359,Z7588,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7609,(R u1 Z11 1)⟩,⟨Z1144,(R Z4694 u112 112),Z1144,Z1144⟩,⟨Z1965,(R Z5786 u60 60),Z1965,Z1965⟩,⟨Z2748,(R Z6952 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3741,(R Z7731 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1357,(R (R Z4894 u72 72) u112 112),Z1357,Z1357⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨Z2872,(R Z7116 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4015 u72 72),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1507 29),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R (R Z6468 u24 24) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3017,(R Z7271 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R Z960 u20 20),Z4487,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),(R Z5554 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6708 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R Z7507 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R (R Z7645 u24 24) u108 108),(R u65 Z32 65)⟩,⟨Z1182,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1182,Z1182⟩,⟨Z1998,(R (R Z5828 u103 103) u112 112),Z1998,Z1998⟩,⟨Z2775,(R (R Z7021 u64 64) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R Z244 u77 77),Z3800,(R Z7751 u108 108),(R Z244 u77 77)⟩,⟨Z1401,(R (R Z5218 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2198,Z6216,Z2198,Z2198⟩,⟨Z2889,Z7139,Z2889,Z2889⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4206 u15 15) u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5287 u15 15) u79 79) u103 103) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2393 45),(R Z6532 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3037,Z7323,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1023 84),Z4553,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1830,(R Z5635 u60 60),Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3261,Z7534,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7663 u24 24),(R u65 Z67 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4839 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2043,Z5980,Z2043,Z2043⟩,⟨Z2797,Z7060,Z2797,Z2797⟩⟩,⟨⟨Z310,Z3848,(R Z7793 u64 64),Z310⟩,⟨(R u76 Z1442 76),(R (R Z5235 u15 15) u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2239 u108 108),Z6284,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2964,(R Z7172 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5303 u15 15) u79 79) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z6580,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3085,(R Z7339 u24 24),Z3085,Z3085⟩⟩,⟨⟨(R u84 Z1039 84),Z4607,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1857,(R Z5705 u60 60),Z1857,Z1857⟩,⟨(R Z2649 u60 60),Z6848,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3322,(R Z7567 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R Z7686 u24 24) u64 64),(R u1 Z104 1)⟩,⟨Z1327,(R (R Z4868 u72 72) u103 103),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6040,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2837 u103 103),(R Z7095 u24 24),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7846,(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),(R Z6404 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R Z7232 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R Z905 u20 20),Z4374,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1760,(R (R Z5459 u96 96) u112 112),Z1760,Z1760⟩,⟨(R u113 Z2518 113),(R Z6636 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7382 u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1118 u24 24),Z4652,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,(R (R Z5738 u96 96) u112 112),Z1937,Z1937⟩,⟨(R u84 Z2670 84),(R Z6866 u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3397,Z7592,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7617 u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z1161,(R (R Z4700 u60 60) u112 112),Z1161,Z1161⟩,⟨Z1969,(R (R Z5791 u103 103) u112 112),Z1969,Z1969⟩,⟨Z2754,(R Z6971 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z176 76),Z3761,Z7736,(R u76 Z176 76)⟩,⟨Z1362,(R (R Z4902 u60 60) u72 72),Z1362,Z1362⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨Z2876,Z7120,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4031 u72 72) u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1533 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6484 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3022 u60 60),Z7307,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4496 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z6736 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),Z7514,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z7650 u24 24),(R u1 Z37 1)⟩,⟨Z1191,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1191,Z1191⟩,⟨Z2030,(R (R Z5854 u60 60) u112 112),Z2030,Z2030⟩,⟨Z2779,Z7039,Z2779,Z2779⟩⟩,⟨⟨(R Z269 u14 14),Z3820,Z7761,(R Z269 u14 14)⟩,⟨Z1407,(R (R Z5222 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2210,(R Z6232 u64 64),Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R Z7144 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4215 u15 15) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5291 u15 15) u79 79) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6540,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3044,Z7327,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1027 84),Z4568,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6821 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3295,(R Z7539 u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R (R Z7667 u24 24) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z4852 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨Z2809,Z7066,Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3854,(R Z7801 u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1449 76),(R (R Z5241 u15 15) u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2244,(R Z6356 u24 24),Z2244,Z2244⟩,⟨(R Z2970 u60 60),Z7202,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z4242 u15 15) u60 60) u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1734,(R (R (R Z5307 u15 15) u60 60) u79 79),Z1734,Z1734⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,(R Z7352 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4627 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),(R (R Z5714 u60 60) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6853,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3328,(R (R Z7571 u24 24) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7690 u108 108),(R u65 Z125 65)⟩,⟨Z1341,(R (R Z4873 u60 60) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6068,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z7100 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z455 u77 77),Z3884,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1488 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6420,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,(R Z7236 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z921 84),Z4422,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,(R Z5484 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,Z7491,Z3158,Z3158⟩⟩,⟨⟨Z1128,(R Z4663 u60 60),Z1128,Z1128⟩,⟨Z1947,Z5755,Z1947,Z1947⟩,⟨(R u84 Z2674 84),Z6876,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3412,Z7597,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R Z7634 u24 24),(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),Z4719,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R Z5799 u60 60),Z1974,Z1974⟩,⟨Z2764,Z6984,Z2764,Z2764⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3765,(R Z7740 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1370,(R (R Z5210 u15 15) u79 79),Z1370,Z1370⟩,⟨(R Z2183 u108 108),Z6184,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2880,(R Z7127 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z532,(R (R Z4039 u60 60) u72 72),Z532,Z532⟩,⟨Z1553,(R (R Z5279 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6500,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3028,Z7311,Z3028,Z3028⟩⟩,⟨⟨Z988,Z4506,Z988,Z988⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2574,(R Z6763 u64 64),Z2574,Z2574⟩,⟨Z3245,Z7522,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7654 u24 24),(R u1 Z41 1)⟩,⟨Z1197,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1197,Z1197⟩,⟨Z2035,(R Z5865 u112 112),Z2035,Z2035⟩,⟨Z2783,Z7044,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z282 78),Z3827,Z7772,(R u78 Z282 78)⟩,⟨Z1411,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1411,Z1411⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z7150,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5295 u15 15) u60 60) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6548,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3048,(R Z7331 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1031 84),Z4587,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,Z5671,Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6831,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7543,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R (R Z7671 u24 24) u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R Z4859 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R Z6004 u108 108),Z2068,Z2068⟩,⟨Z2818,Z7084,Z2818,Z2818⟩⟩,⟨⟨Z360,Z3866,(R Z7811 u64 64),Z360⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5245 u15 15) u79 79),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6372,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2976,Z7207,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4247 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R (R (R Z5311 u15 15) u60 60) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6609,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3101 u108 108),(R Z7363 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4632 u103 103) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R (R Z5720 u96 96) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2661 84),Z6857,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3351,(R (R Z7577 u24 24) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R Z7704 u64 64),(R u65 Z129 65)⟩,⟨Z1348,(R (R (R Z4878 u72 72) u103 103) u112 112),Z1348,Z1348⟩,⟨Z2133,Z6096,Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),Z7105,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z3959,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,Z7249,Z2995,Z2995⟩⟩,⟨⟨Z926,(R Z4452 u112 112),Z926,Z926⟩,⟨Z1787,(R (R Z5500 u60 60) u112 112),Z1787,Z1787⟩,⟨(R u49 Z2527 49),Z6668,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),Z7495,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1134,(R Z4675 u112 112),Z1134,Z1134⟩,⟨Z1954,(R Z5764 u103 103),Z1954,Z1954⟩,⟨(R u49 Z2687 49),(R Z6889 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3422,Z7601,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7606,(R u1 Z8 1)⟩,⟨Z1141,(R Z4684 u60 60),Z1141,Z1141⟩,⟨Z1962,(R Z5779 u112 112),Z1962,Z1962⟩,⟨Z2731,Z6949,Z2731,Z2731⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3735,Z7725,(R (R Z162 u12 12) u20 20)⟩,⟨Z1354,(R (R Z4886 u60 60) u72 72),Z1354,Z1354⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z2869,(R Z7110 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4007 u72 72) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1502 29),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z6456 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R Z7264 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z957 u20 20),Z4474,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1801,(R Z5529 u60 60),Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3206,(R Z7504 u24 24),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R (R Z7642 u24 24) u64 64),(R u65 Z29 65)⟩,⟨Z1179,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1179,Z1179⟩,⟨Z1987,Z5816,Z1987,Z1987⟩,⟨Z2772,(R Z7009 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R Z7747 u64 64),(R u65 Z227 65)⟩,⟨Z1386,(R (R Z5215 u15 15) u79 79),Z1386,Z1386⟩,⟨(R Z2188 u108 108),Z6204,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2885,Z7135,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4199 u15 15) u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1566 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3033,Z7318,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4528 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6796,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3258,Z7531,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R (R Z7660 u24 24) u108 108),(R u65 Z64 65)⟩,⟨Z1231,(R (R Z4835 u60 60) u72 72),Z1231,Z1231⟩,⟨Z2040,Z5964,Z2040,Z2040⟩,⟨Z2790,(R Z7056 u24 24),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3843,(R (R Z7781 u64 64) u108 108),Z300⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z5232 u15 15) u60 60) u79 79),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,(R Z7166 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4231 u15 15) u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5300 u15 15) u60 60) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6568 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3080,(R (R Z7336 u24 24) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4603 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1850,Z5697,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6841 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3318,(R (R Z7551 u64 64) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R (R Z7681 u24 24) u64 64),(R u1 Z101 1)⟩,⟨Z1321,(R (R Z4865 u60 60) u72 72),Z1321,Z1321⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6024,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R Z2834 u103 103),Z7089,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z406,Z3876,(R (R Z7832 u64 64) u108 108),Z406⟩,⟨(R u29 Z1474 29),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z6392,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,(R Z7229 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z883,Z4322,Z883,Z883⟩,⟨Z1755,(R Z5438 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6625 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7369 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1114,(R (R Z4639 u60 60) u103 103),Z1114,Z1114⟩,⟨Z1924,(R (R Z5733 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u84 Z2667 84),(R Z6863 u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3373,Z7589,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7610,(R u1 Z12 1)⟩,⟨Z1145,(R Z4695 u112 112),Z1145,Z1145⟩,⟨Z1966,(R Z5787 u60 60),Z1966,Z1966⟩,⟨Z2749,Z6957,Z2749,Z2749⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3756,Z7733,(R (R Z166 u12 12) u20 20)⟩,⟨Z1358,(R (R Z4897 u72 72) u112 112),Z1358,Z1358⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨Z2873,(R (R Z7117 u24 24) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4019 u72 72) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1509 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R Z6472 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3018,(R (R Z7277 u64 64) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z967 84),Z4488,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),(R Z5567 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6712 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,(R (R Z7511 u24 24) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7646 u24 24),(R u65 Z34 65)⟩,⟨Z1183,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1183,Z1183⟩,⟨Z1999,(R (R Z5832 u60 60) u103 103),Z1999,Z1999⟩,⟨Z2776,Z7029,Z2776,Z2776⟩⟩,⟨⟨Z247,Z3811,(R Z7752 u108 108),Z247⟩,⟨Z1402,(R (R (R Z5219 u15 15) u60 60) u79 79),Z1402,Z1402⟩,⟨Z2199,Z6220,Z2199,Z2199⟩,⟨Z2891,Z7140,Z2891,Z2891⟩⟩,⟨⟨Z554,(R (R Z4207 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1594 93),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z6536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3038,Z7324,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4559 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1831,(R Z5638 u112 112),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6809,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3263,Z7535,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7664 u24 24),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R (R Z4849 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R Z5984 u24 24),Z2044,Z2044⟩,⟨Z2801,Z7062,Z2801,Z2801⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3849,(R Z7795 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1443,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1443,Z1443⟩,⟨(R Z2240 u108 108),Z6288,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2965,Z7174,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),Z6584,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3087,(R Z7340 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1040 84),Z4619,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1860,(R Z5706 u60 60),Z1860,Z1860⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6849 u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3324,(R Z7568 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R (R Z7687 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z1329,(R Z4869 u72 72),Z1329,Z1329⟩,⟨(R u45 Z2095 45),Z6052,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2838 u103 103),Z7097,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7848 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z6408,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2988,(R Z7233 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R Z906 u20 20),Z4381,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,(R Z5468 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z6640 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7390,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4655 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5743 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2671,(R Z6867 u108 108),Z2671,Z2671⟩,⟨Z3399,Z7593,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7625,(R u65 Z21 65)⟩,⟨Z1166,(R Z4704 u112 112),Z1166,Z1166⟩,⟨Z1971,(R Z5792 u103 103),Z1971,Z1971⟩,⟨Z2757,(R Z6974 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u84 Z177 84),Z3762,Z7737,(R u84 Z177 84)⟩,⟨Z1365,(R Z4903 u72 72),Z1365,Z1365⟩,⟨Z2179,(R Z6168 u64 64),Z2179,Z2179⟩,⟨Z2877,(R Z7121 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4032 u72 72) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5276 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2337 45),(R Z6488 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3023 u60 60),(R Z7308 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4498,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,(R Z5595 u60 60),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6740,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3237,(R Z7515 u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3586,(R (R Z7651 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z1193,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1193,Z1193⟩,⟨Z2032,(R Z5856 u112 112),Z2032,Z2032⟩,⟨Z2780,Z7040,Z2780,Z2780⟩⟩,⟨⟨Z270,Z3821,(R Z7767 u64 64),Z270⟩,⟨Z1408,(R (R Z5223 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2211,Z6240,Z2211,Z2211⟩,⟨(R u49 Z2901 49),(R Z7145 u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4216 u15 15) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5292 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6541 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3045,Z7328,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1028 84),Z4574,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1835,(R Z5667 u112 112),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R (R Z6822 u24 24) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3301,Z7540,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R (R Z7668 u24 24) u108 108),Z87⟩,⟨(R u93 Z1287 93),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6000,Z2048,Z2048⟩,⟨Z2810,(R Z7067 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3855,(R (R Z7802 u64 64) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,⟨(R Z2972 u60 60),(R Z7203 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4243 u15 15) u60 60) u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1735,(R (R Z5308 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z6600 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3096,Z7353,Z3096,Z3096⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4628 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1869 u108 108),(R Z5715 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6854,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3335,(R Z7572 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7696 u64 64),(R u65 Z126 65)⟩,⟨Z1342,(R Z4874 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z7101,Z2843,Z2843⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z6424 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,(R (R Z7237 u24 24) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z922 84),Z4429,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1770,(R Z5489 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3179 u64 64),Z7492,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1131,(R Z4664 u60 60),Z1131,Z1131⟩,⟨Z1948,Z5757,Z1948,Z1948⟩,⟨Z2675,(R Z6877 u64 64),Z2675,Z2675⟩,⟨Z3413,(R Z7598 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7635 u24 24),(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),(R Z4728 u60 60),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z5800,Z1975,Z1975⟩,⟨Z2768,(R Z6985 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z194,Z3767,(R Z7741 u108 108),Z194⟩,⟨Z1380,(R (R (R Z5211 u15 15) u79 79) u96 96),Z1380,Z1380⟩,⟨(R Z2184 u108 108),(R Z6188 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2881,Z7128,Z2881,Z2881⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4047 u72 72),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1554 29),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6504,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3029,Z7312,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1016 84),Z4510,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,(R Z5612 u112 112),Z1823,Z1823⟩,⟨Z2575,Z6766,Z2575,Z2575⟩,⟨Z3246,Z7523,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7655 u24 24),(R u1 Z42 1)⟩,⟨Z1198,(R (R Z4808 u72 72) u112 112),Z1198,Z1198⟩,⟨Z2036,Z5874,Z2036,Z2036⟩,⟨Z2784,Z7045,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z290 78),Z3829,(R Z7775 u64 64),(R u78 Z290 78)⟩,⟨Z1412,(R (R Z5228 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2232,Z6256,Z2232,Z2232⟩,⟨(R u113 Z2928 113),(R Z7151 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1659,(R (R Z5296 u15 15) u79 79),Z1659,Z1659⟩,⟨(R (R Z2460 u16 16) u64 64),Z6552,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3049,(R Z7332 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1032 84),Z4588,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1839,(R Z5683 u103 103),Z1839,Z1839⟩,⟨(R u113 Z2613 113),(R Z6832 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7544,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z4860 u72 72) u103 103),Z1304,Z1304⟩,⟨(R (R Z2077 u103 103) u112 112),Z6008,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2820,Z7085,Z2820,Z2820⟩⟩,⟨⟨Z366,Z3868,(R Z7816 u64 64),Z366⟩,⟨(R u29 Z1468 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6376 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2978,(R Z7215 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4250 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R (R Z5312 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6612,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3102 u108 108),Z7364,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4634 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R (R Z5722 u60 60) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,Z6858,Z2662,Z2662⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,Z7707,(R u65 Z130 65)⟩,⟨Z1349,(R (R Z4879 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2136,(R Z6100 u64 64),Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7106 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3970,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1495 93),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,(R Z7250 u108 108),Z2996,Z2996⟩⟩,⟨⟨Z927,Z4456,Z927,Z927⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,Z7499,Z3195,Z3195⟩⟩,⟨⟨Z1135,(R Z4676 u112 112),Z1135,Z1135⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6918,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34291 ok34291)
