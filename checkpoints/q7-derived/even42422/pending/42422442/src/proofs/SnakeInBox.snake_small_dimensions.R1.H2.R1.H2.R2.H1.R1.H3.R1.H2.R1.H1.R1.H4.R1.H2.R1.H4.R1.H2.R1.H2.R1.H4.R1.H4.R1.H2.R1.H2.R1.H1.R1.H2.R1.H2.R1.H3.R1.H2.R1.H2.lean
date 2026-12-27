import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30297 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15839494332) (lf 1622086) (lf 548869)) (node (lf 122058542669974) (lf 900814488306475052) (lf 122058542669974) (lf 122058542669974)) (node (lf 3825639449) (lf 7527055295275178770462) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 118756383326216) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 40133852274697) (lf 3457327) (lf 8560262135479863541828) (lf 40133852274697)) (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564831) (lf 8265042157312772997160) (lf 1564831) (lf 1564831)) (node (lf 122060556353738) (lf 127552744914956) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 7822194185559232315408) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 7822239238048180518958) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 130851414065166) (lf 7047258149) (lf 7047258149))) (node (node (lf 30238650343447) (lf 819738699561877528) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 7527172407557188288576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 90170020102166) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1998964) (lf 1335443)) (node (lf 99517413531813) (lf 878301994572759086) (lf 99517413531813) (lf 99517413531813)) (node (lf 864792845495992488) (lf 819741998834958366) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061472918) (lf 8560081958509419560968) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 130856380121176) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 116553870327875) (lf 128105521160329) (lf 128105521160329)) (node (lf 1597507) (lf 7895990184446622285868) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 8707610877302113878028) (lf 6510338127) (lf 6510338127))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715651750) (lf 810727102998806544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 8265060175009817395246) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 7674638246268285353998) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782145171) (lf 756694358199435294) (lf 118209782145171) (lf 118209782145171)) (node (lf 6936804533563976614036) (lf 8264952076524132401176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 7822338331533634011208) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 129753378816036) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 10000375941) (lf 3211543) (lf 6789194543922755797030) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 864790095440904244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564843) (lf 8265060166213724373022) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 8707908112678497615880) (lf 6510288969) (lf 6510288969))) (node (node (lf 3020005381) (lf 3162439) (lf 3020005381) (lf 3020005381)) (node (lf 1417261) (lf 7379382255796850196496) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 8707745985290935238668) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7674638247921714299016) (lf 878296495001272336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11215841098488869093392) (lf 8265006115321614434320) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15772262603) (lf 7896071253637961613364) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8560226076996030562318) (lf 15503777959) (lf 15503777959))) (node (node (lf 48932092846101) (lf 107212987547678) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957911) (lf 7896125281440327368728) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1008923970718318670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 101166881374256) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7969885249331675054128) (lf 4765048839)) (node (lf 31338833174565) (lf 1008906378532118582) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 7527055300772736909352) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 81373255860236) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 25839664226315) (lf 3391829) (lf 25839664226315) (lf 25839664226315)) (node (lf 97318390292621) (lf 7895918111459421437968) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 963864884029276204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 6124994650483552600078) (lf 1990885) (lf 1990885))) (node (node (lf 46732801155093) (lf 918813493921603600) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460905) (lf 6420178589958019465240) (lf 12953460905) (lf 12953460905)) (node (lf 130306155323589) (lf 7527136373262611120182) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 972878684850651272) (lf 918841537642201128) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515577) (lf 7895963155152276619294) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 7305550239107557474312) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 130854232637496) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 16510599358) (lf 135253889826896) (lf 1106053)) (node (lf 319523) (lf 94568939372588) (lf 319523) (lf 319523)) (node (lf 3825541145) (lf 8264925058224903012382) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 135249057988616) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 134153572876356) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 1008916274136809539) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 8265060171711282511912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794717) (lf 6493992581253686394892) (lf 794717) (lf 794717))) (node (node (lf 783713206245908614) (lf 3490145) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 25841409253391) (lf 6715398548333900709904) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333810761) (lf 7527136368864564609070) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549))) (node (node (lf 84023517438318590189256710) (lf 900803493190197272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 6715398552731947221016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 8265042170506912530496) (lf 53331750412365) (lf 53331750412365)) (node (lf 61029808201775) (lf 107762206408726) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 8707610890496253411364) (lf 1409359877)) (node (lf 125905424130181) (lf 900815587818102830) (lf 125905424130181) (lf 125905424130181)) (node (lf 864792845361676440) (lf 7527136360068471586846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973401685) (lf 8560172030501967134728) (lf 5973401685) (lf 5973401685))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 123151745400899) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 6789194529629104635916) (lf 6375989279) (lf 6375989279))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959233624260750) (lf 7084369458605781860368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668971721) (lf 7896161322331974303790) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 96766553096206) (lf 7449927719) (lf 7449927719))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 1008916274136858696) (lf 15101206729) (lf 15101206729)) (node (lf 15906709681) (lf 1343524) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 8707836071577133973542) (lf 13221666949)) (node (lf 100617059377319) (lf 954862082686738484) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575925) (lf 7896161313535881281566) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509781) (lf 129751499767816) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112709673787531) (lf 3440973) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964965) (lf 7895891089861657165840) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 7896071249239915102252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 7969930265536739541004) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 8265042144118633463824) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 7896107282434980642868) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8781623034677966864398) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122774184073) (lf 963877533244899358) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1008889885857792024) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 6493884492663606050824) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 118759067680816) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 8560262124484747264048) (lf 13355786375)) (node (lf 26940786663433) (lf 918839888039215168) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 8264925063722461151272) (lf 4228309039) (lf 4228309039)) (node (lf 761939) (lf 7305577262904345001996) (lf 761939) (lf 761939))) (node (node (lf 25840603750411) (lf 3359063) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390243469) (lf 6641584550441164013584) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 7969669057857863204878) (lf 1990887) (lf 1990887))) (node (node (lf 46732801122309) (lf 954842291477176336) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 711652309242986520) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194458083372) (lf 129752305074196) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 156136825651212) (lf 1008898681950724136) (lf 156136825651212) (lf 156136825651212)) (node (lf 3825655861) (lf 6715389548831227346974) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 8781289765007005958152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815065) (lf 114362363281476) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1769560) (lf 1597573)) (node (lf 1400995) (lf 954870334929666092) (lf 1400995) (lf 1400995)) (node (lf 106115288719529) (lf 7527082316872943042590) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 90169080578056) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 84122371432581) (lf 3473717) (lf 118760544075846) (lf 84122371432581)) (node (lf 128104447402121) (lf 112163272900684) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 8265096200508301541416) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854093) (lf 3211625) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 783705505234534416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 6789149494732342476814) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301511) (lf 83568118751256) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740181) (lf 783709903281045528) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 8265060184905422045248) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958119) (lf 134150485868566) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 96768029491236) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 95662746656814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516147) (lf 8265006123018195828766) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 108860778528776) (lf 5973401673) (lf 5973401673))) (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 1008922877850550356) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 7896017206044386557996) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 96766418878476) (lf 1827031) (lf 1827031))) (node (node (lf 114908697059469) (lf 123158389325859) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365777) (lf 7822239221555506102288) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769540) (lf 7379517383576880857140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 7674728318260832927758) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900678) (lf 878301993499017246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 7822284261949826400280) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008921229187940496) (lf 954875276826361932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 130857723297968) (lf 114360350015526) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 130853024677926) (lf 1543577607)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 499765) (lf 6715389554328785485864) (lf 499765) (lf 499765)) (node (lf 123709622509721) (lf 6124958620587021942796) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552868493) (lf 3359055) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834058006599) (lf 7822320301741961707564) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095056) (lf 8781623033578455236620) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 8265060158517142978576) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162573) (lf 7896125296833490157620) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 82473304375316) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715094446217) (lf 878296496611885096) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418967) (lf 6346436652957855711262) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632852) (lf 7969624018563054534664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 135251742343216) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 7527082322370501181480) (lf 12953575599) (lf 12953575599)) (node (lf 680011) (lf 90169349013516) (lf 680011) (lf 680011))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 8264898028930557345808) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852103) (lf 7527082325669036064814) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 96766553096206) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235077) (lf 1008895936393117712) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 6641584554839210524696) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 918834384776822838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 9002749779680795328532) (lf 15906726093) (lf 15906726093))) (node (node (lf 1288081172555022350) (lf 810742501865848876) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 31339772715033) (lf 774706002561171486) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834291348) (lf 82472499068936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7047159865) (lf 134153572876356) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 130857722298476) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1008900885470511148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288703129) (lf 8264952079822667284510) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 6789194527430081380360) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 110512261177481) (lf 3408183) (lf 129756331606096) (lf 110512261177481)) (node (lf 128104447385737) (lf 963882483530252364) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624304824) (lf 7084333445201925619756) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810645) (lf 6789149493632830849036) (lf 1810645) (lf 1810645))) (node (node (lf 44533509398543) (lf 3342701) (lf 44533509398543) (lf 44533509398543)) (node (lf 96218744414351) (lf 6715425569931664982032) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 8265042160611307880494) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 8707610878401625505806) (lf 16443547845) (lf 16443547845))) (node (node (lf 118207768879239) (lf 963853888912908312) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025317) (lf 6715425574329711493144) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 7896161332227578953792) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 96768029491236) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 127554355527716) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1008901984982138926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564861) (lf 8265042151815214858270) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 8560262102494514708488) (lf 6510288981) (lf 6510288981))) (node (node (lf 5167489035) (lf 3547567) (lf 5167489035) (lf 5167489035)) (node (lf 11745452171) (lf 6346364587667236257808) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555800657) (lf 101164465455116) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 114908697043081) (lf 756694357259911184) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605737) (lf 7527136352371890192400) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262142083443769480) (lf 7379562419573154644020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 7969885230639977381902) (lf 16040911047) (lf 16040911047))) (node (node (lf 48929945346069) (lf 918821190502998046) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 7822320290746845429784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 8265096220299510841420) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 7305793455477668479024) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 918841538581725238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581245) (lf 8264916056523206393896) (lf 1581245) (lf 1581245)) (node (lf 119311307448473) (lf 7674485122781442850828) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 918828891648401546) (lf 3539279) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238059478307651596) (lf 7379409277394614468624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 7822338316140471222316) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 130851279847436) (lf 876647) (lf 876647))) (node (node (lf 5704425491) (lf 900809545336029200) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 7896161305839299887120) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 1008905279020580916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 8559964871516177481748) (lf 15906726091) (lf 15906726091))) (node (node (lf 828746454143238280) (lf 819747502097350696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 7379454321087469649950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 6051171642093026263048) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 114361557975096) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 8560181070686570725444) (lf 13745036271623)) (node (lf 31338833158153) (lf 1008911880586788928) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 7822284270745919422504) (lf 12819292319) (lf 12819292319)) (node (lf 1810635) (lf 107761535320076) (lf 1810635) (lf 1810635))) (node (node (lf 96216999387271) (lf 3473755) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486540) (lf 7084324422609508073488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 114358739402766) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 954862087250813074) (lf 774708756306296856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 7231952420594004721684) (lf 15906676909) (lf 15906676909))) (node (node (lf 105014031999119) (lf 864785690750451747) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953542169) (lf 6641611579735509680158) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 101164197019656) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443613373) (lf 118760544075846) (lf 16443613373) (lf 16443613373)))))) (node (node (node (node (node (lf 548871) (lf 134156258083004) (lf 118761215164496) (lf 548871)) (node (lf 122058542669966) (lf 900827139401121836) (lf 122058542669966) (lf 122058542669966)) (node (lf 35737953443865) (lf 783713201815928862) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215052822) (lf 127552476479496) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 40134926016521) (lf 3506479) (lf 8707836088069808390212) (lf 40134926016521)) (node (lf 57728185999369) (lf 109964249645128) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 918826688195428392) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525))) (node (node (lf 711647915559436422) (lf 3408225) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349391) (lf 7895981161854204739600) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 7896026214343152943150) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 135249460641806) (lf 7315693637) (lf 7315693637))) (node (node (lf 47830836387863) (lf 864780748853870616) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 900825483825446976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 91269531746326) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 3178761) (lf 2015350) (lf 1597587)) (node (lf 95119098552453) (lf 864786796906020910) (lf 95119098552453) (lf 95119098552453)) (node (lf 864792845495992472) (lf 7822239229252087496734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 96766150443016) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399558) (lf 3391803) (lf 130857722298476) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 116561319460942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 8781397853597086302220) (lf 6510338079) (lf 6510338079))) (node (node (lf 10035244958226898321416) (lf 3252619) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781442908838841073806) (lf 7822230214356251344912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 954858784151945262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 7969786151448175050766) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488007) (lf 878294296917508126) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759972) (lf 7084369463003828371480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 7896125307828606435400) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040927409) (lf 130852890460196) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 8707800042780114944038) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 878307492533633076) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1466539) (lf 954849988058923038) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 8781695088973470040072) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 5167751181) (lf 3211591) (lf 5167751181) (lf 5167751181)) (node (lf 26941055131685) (lf 7526956208386795044880) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 107761535320076) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 936845489248256140) (lf 783715955024183312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526761) (lf 7527172381168909221904) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758980235) (lf 8265006135112823734324) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560988180) (lf 954849988058832926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 8265060162915189489688) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 107763951239216) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8560181059691454447664) (lf 9597689991)) (node (lf 22542605918217) (lf 1008913531129298998) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 783718699374067752) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 6051198665889813790732) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 25840603766799) (lf 3424597) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577771) (lf 8264852992934283558928) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 1008900880974069804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 6789077437138304417806) (lf 1876163) (lf 1876163))) (node (node (lf 3556941829) (lf 918841536031588368) (lf 3556941829) (lf 3556941829)) (node (lf 11879653521) (lf 6641539518842936737816) (lf 11879653521) (lf 11879653521)) (node (lf 114912724033677) (lf 864791189248278582) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639370194860933164) (lf 114359142055956) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 156134677839884) (lf 92369916117032) (lf 156134677839884) (lf 156134677839884)) (node (lf 35737953558581) (lf 8264898036627138740254) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 7969633025762309292040) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 134152767569976) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138821) (lf 15973728446) (lf 1704016) (lf 1138821)) (node (lf 417827) (lf 94563235029036) (lf 417827) (lf 417827)) (node (lf 106115288719541) (lf 6715425577628246376478) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 1114120) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 92918464454791) (lf 3375413) (lf 114362497499206) (lf 92918464454791)) (node (lf 101716705222823) (lf 1008916280780783688) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047702576) (lf 954855485617061928) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 7231862344203410636812) (lf 6241820749) (lf 6241820749))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 864786791201767470) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 8707601871202370748430) (lf 15906709733) (lf 15906709733))) (node (node (lf 84023517546404981246148614) (lf 900827138058944536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 7084333434206809341976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523155985) (lf 918839882334961728) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503516619794991923246) (lf 108861718052886) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 91270471270436) (lf 2483101701)) (node (lf 99517413499013) (lf 918829986596020270) (lf 99517413499013) (lf 99517413499013)) (node (lf 516157) (lf 864777995108745246) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 107761266884616) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 123158389325902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 7969786150348663422988) (lf 15101321431) (lf 15101321431))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450033) (lf 7379517363785671557136) (lf 1450033) (lf 1450033)) (node (lf 119311039013001) (lf 8265096203806836424750) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 7305739393590442262542) (lf 7986798663) (lf 7986798663))) (node (node (lf 7895918115861830975622) (lf 878297595452440606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 7379562404179991855128) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085524113) (lf 7896161336625625464904) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906513073) (lf 96768163708966) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 118758396592166) (lf 13221798021)) (node (lf 127005338443943) (lf 963869282075697204) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575917) (lf 8265096195010743402526) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 130851011411976) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 112711552835723) (lf 3457357) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 8264825971336519286800) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 114358605185036) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3422740499) (lf 878300893047848976) (lf 3422740499) (lf 3422740499)) (node (lf 11879702697) (lf 918813494055895056) (lf 11879702697) (lf 11879702697)) (node (lf 42336231399437) (lf 8265042163909842763828) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 8707908115977032499214) (lf 15638257833) (lf 15638257833))) (node (node (lf 101715094462601) (lf 1008893184392585246) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 7896161310237346398232) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 6789032397843495747592) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 127555160834096) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 8707836077074692112432) (lf 10134610055)) (node (lf 57727649128487) (lf 918841539252813888) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 761931) (lf 81373255860236) (lf 761931) (lf 761931))) (node (node (lf 43432789794827) (lf 3408215) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915728511117) (lf 7084306408210998558736) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964805) (lf 6715425586424339398702) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 8559964868217642598414) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840614172431630340) (lf 954852740864573456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 7822131139562495524888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 900819986267308086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941739) (lf 134150351650836) (lf 1941739) (lf 1941739))) (node (node (lf 1279072875734794252) (lf 1008913530189774888) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 35737953558569) (lf 7084324430306089467934) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 5534689829625983565832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815033) (lf 118760409858116) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 129757942218856) (lf 1138823)) (node (lf 1466531) (lf 963864889196724268) (lf 1466531) (lf 1466531)) (node (lf 106115288719513) (lf 810734799580200990) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 7969741112153366380552) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001325701) (lf 3506485) (lf 129755660517446) (lf 92919001325701)) (node (lf 101716705222821) (lf 954875276826345539) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171377) (lf 8265105207707556298792) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 8781388846397831544844) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898509) (lf 3309929) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 7822203192758487072784) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 7527172397661583638574) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 7305658328797149446158) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985504407) (lf 107212584894488) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025331) (lf 7822203197156533583896) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 954868679756595264) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1228822) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 8707836070477622345764) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 107214061289518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516139) (lf 7527172388865490616350) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 7969930263337716285448) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 909820592747806859) (lf 3473729) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745468587) (lf 1008923970718318659) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 7674674273965792755724) (lf 14967038111) (lf 14967038111))) (node (node (lf 97316511015049) (lf 684626312694005776) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622121) (lf 7896026197850478526480) (lf 35737416622121) (lf 35737416622121)) (node (lf 7969930299079227113608) (lf 7527091336166825705524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7969876223440722624526) (lf 15638257863) (lf 15638257863))) (node (node (lf 1253401) (lf 864777994370547742) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 7896071238244798824472) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 963882476215320652) (lf 5839167571) (lf 5839167571)) (node (lf 130857723101360) (lf 118758396592166) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 7231952435987167510576) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 864791194952532022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 499757) (lf 7084324435803647606824) (lf 499757) (lf 499757)) (node (lf 119311441666201) (lf 6493893502061884063756) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112711552835717) (lf 3408207) (lf 112711552835717) (lf 112711552835717)) (node (lf 90671650296583557193433100) (lf 6641539514444890226704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47833655336967) (lf 7896107278036934131756) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709958062288) (lf 118756651761676) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 945853788350218387) (lf 864770297789153296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751766697) (lf 954842291477528592) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 6124994653782087483412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307280490633) (lf 783718705078321192) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 6420223629252828135454) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 76974940848136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443416757) (lf 1441840) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575583) (lf 8264952085320225423400) (lf 12953575583) (lf 12953575583)) (node (lf 1558297154291384394) (lf 91268860657676) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 87420906365067) (lf 3539287) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 6420241635954756255760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 810743595673223214) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 101164599672846) (lf 1925283) (lf 1925283))) (node (node (lf 117110136316053) (lf 1008885487811190800) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 7084306412609045069848) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 7822338321638029361206) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 6789149498030877360148) (lf 15906726061) (lf 15906726061))) (node (node (lf 1288081174635470870) (lf 878300894926897196) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 3825655849) (lf 7822194193255813709854) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 135253084520516) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1933420) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1008900880973979692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101716973658265) (lf 7084369466302363254814) (lf 101716973658265) (lf 101716973658265)) (node (lf 8191327264458147414166) (lf 7231916385199915925512) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110512261243017) (lf 3424567) (lf 130855843250256) (lf 110512261243017)) (node (lf 101716705222793) (lf 1008918477656555596) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115624304816) (lf 7527055302971760164908) (lf 106115624304816) (lf 106115624304816)) (node (lf 1810637) (lf 7305658327697637818380) (lf 1810637) (lf 1810637))) (node (node (lf 26939175837705) (lf 3285391) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 7084360451406527102992) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 918829986730311726) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 8781397854696597929998) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782161559) (lf 963877532842246168) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396576851988690042896) (lf 8265096213702441074752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960233) (lf 101166076067876) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 8781713118765142343716) (lf 10000343173)) (node (lf 1368103) (lf 1008901980485607470) (lf 1368103) (lf 1368103)) (node (lf 1548467) (lf 918821190637289502) (lf 1548467) (lf 1548467)) (node (lf 53332287332377) (lf 8707836055084459556872) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 3020038157) (lf 3178821) (lf 3020038157) (lf 3020038157)) (node (lf 15772016811) (lf 6420151563962208682000) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 819749695416352812) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 7305793435686459179020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559501) (lf 878294295977984016) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941055115281) (lf 864770298527350800) (lf 26941055115281) (lf 26941055115281)) (node (lf 8560262142083443753096) (lf 7527136372163099492404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 8560181040999756775438) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301641) (lf 918841536971112478) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 7896107267041817853976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 8265105227498765598796) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 134151559610406) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 7969876242132420296752) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 100060793167926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058221) (lf 6715398561528040243240) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 7969633027961332547596) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 918828891447050372) (lf 3178833) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238057828838834188) (lf 7526983229984559317008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 7896125292435443646508) (lf 118210990497927) (lf 118210990497927)) (node (lf 942147) (lf 81373390077966) (lf 942147) (lf 942147))) (node (node (lf 1677893637) (lf 900799095143686160) (lf 1677893637) (lf 1677893637)) (node (lf 12953460909) (lf 8265096187314162008080) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 8265096207105371308084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 90169885884436) (lf 15906726059) (lf 15906726059))) (node (node (lf 972861642219094152) (lf 878301994170105896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 7527028273677414498334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771155) (lf 6124958618387998687240) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880279) (lf 118759604551736) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 22541129293831) (lf 3457325) (lf 9002902928456405270596) (lf 22541129293831)) (node (lf 57728185999397) (lf 1008911876090257472) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564855) (lf 8265006128515753967656) (lf 1564855) (lf 1564855)) (node (lf 1827027) (lf 108861046964236) (lf 1827027) (lf 1827027))) (node (node (lf 96217938927759) (lf 3490139) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 7379472327789397770256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 118756785979406) (lf 7315726437) (lf 7315726437))) (node (node (lf 954862087049461892) (lf 810737553325326360) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 6641602569237720039448) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 7896161326730020814902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941709) (lf 7969822183543728963604) (lf 1941709) (lf 1941709))) (node (node (lf 122606218043535) (lf 864785697394393132) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 6715398556030482104350) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 107761266884616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16376496348) (lf 127556637229126) (lf 16376496348) (lf 16376496348)))))) (node (node (node (node (node (lf 548883) (lf 16510730462) (lf 127557308317776) (lf 548883)) (node (lf 999903581552427150) (lf 918828892922937388) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543145) (lf 7822203200455068467230) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038389123694614) (lf 130851011411976) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 79791760533807327459983364) (lf 3522863) (lf 118760409858116) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 954873085252239432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806208975238779568176) (lf 7822338313941447966760) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321749) (lf 130851279847436) (lf 6510321749) (lf 6510321749))) (node (node (lf 783705509597364358) (lf 3440993) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 8264916043329066860560) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166948361) (lf 8264961095818015064110) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1163278) (lf 7315693605) (lf 7315693605))) (node (node (lf 47832447000599) (lf 864774695835664408) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 8264916047727113371672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 96767089967126) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 864786790463569966) (lf 125905692598437) (lf 125905692598437)) (node (lf 833265998702641304) (lf 8264961087021922041886) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379454317793767399556) (lf 3440955) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 117653516173379) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 6715425585324827770924) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 9076545758776975998988) (lf 6376054863) (lf 6376054863))) (node (node (lf 10035389073414974177288) (lf 3424633) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959783715651726) (lf 7896017190651223769104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502109321) (lf 963865983540903982) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8560081961807954444302) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759956) (lf 7379517368183718068248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 8265060189303468556360) (lf 15101206733) (lf 15101206733)) (node (lf 16040730801) (lf 134151425392676) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 8781587019075087368230) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 918841538447507508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222563498) (lf 963857187447881758) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510288921) (lf 127552476479496) (lf 6510288921) (lf 6510288921))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 684626313432203280) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172896167502018) (lf 864785691690139692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401323098192) (lf 7969885229540465754124) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 936845489248256136) (lf 783705504496336912) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 900799095546380304) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 7527172400960118521908) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 8560262105793049591822) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573028832560988168) (lf 954870333990141982) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091751) (lf 954846689524039704) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 5239505895649074839560) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 108863462883376) (lf 10134560903)) (node (lf 57727112241189) (lf 900825483422752832) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592303) (lf 7822203205952626606120) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 6493920523659648335884) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 43432789811215) (lf 3490133) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 6346436645261274316816) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 7305586271203111387150) (lf 1876131) (lf 1876131))) (node (node (lf 5704425477) (lf 89619861979152) (lf 5704425477) (lf 5704425477)) (node (lf 12953460881) (lf 7084261376612771282968) (lf 12953460881) (lf 12953460881)) (node (lf 130305886822541) (lf 7822284278442500816950) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 118757188632596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 156136825323532) (lf 107213658636328) (lf 156136825323532) (lf 156136825323532)) (node (lf 31339772813353) (lf 6420241643651337650206) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 8559928836122088685576) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 1507384) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204357) (lf 135255903944894) (lf 127557845188696) (lf 1204357)) (node (lf 1351843) (lf 107213927071788) (lf 1351843) (lf 1351843)) (node (lf 101717107974313) (lf 7084360459103108497438) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 6789140484234552836104) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 110510650499207) (lf 3391797) (lf 8560262136579375169606) (lf 110510650499207)) (node (lf 128104984289447) (lf 112155421147171) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047669808) (lf 963862685006020648) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761941) (lf 7305649320498383061004) (lf 761941) (lf 761941))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 7379481334988652527632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 7822284274044454305838) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645))) (node (node (lf 87421443301523) (lf 918817891968114712) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 7379481339386699038744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958123) (lf 114359276273686) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 6789194542823244169252) (lf 4630585349)) (node (lf 125906229502117) (lf 918841538044854318) (lf 125906229502117) (lf 125906229502117)) (node (lf 499763) (lf 7822284265248361283614) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 7969885227341442498568) (lf 6510288983) (lf 6510288983))) (node (node (lf 13624254603) (lf 3375425) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 963886874261880899) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 810742496161595436) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 8560081960708442816524) (lf 1843423) (lf 1843423))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365801) (lf 7527091316375616405520) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035209) (lf 8265105211006091182126) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 7969822180245194080270) (lf 6912794663) (lf 6912794663))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796951) (lf 7527136356769936703512) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 8265096218100487585864) (lf 14027399313) (lf 14027399313)) (node (lf 15638077617) (lf 101166210285606) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1105927) (lf 3375389) (lf 8707908129171172032550) (lf 1105927)) (node (lf 100616656707719) (lf 1008905283517022260) (lf 100616656707719) (lf 100616656707719)) (node (lf 532541) (lf 8265105202209998159902) (lf 532541) (lf 532541)) (node (lf 119311441764505) (lf 78074720927756) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 6198817656675055681552) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 8560262104693537964044) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783057) (lf 7822338300747308433424) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162629) (lf 918833285265195060) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 129751902421006) (lf 15638241481) (lf 15638241481))) (node (node (lf 119307280507017) (lf 1008913529518686238) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669463) (lf 8265096191712208519192) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 7231754255613330292744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 129754184122416) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 118759067680816) (lf 11208351879)) (node (lf 31338833174537) (lf 105558351306816) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 7084360464600666636328) (lf 4228243487) (lf 4228243487)) (node (lf 778323) (lf 82472767504396) (lf 778323) (lf 778323))) (node (node (lf 43432789794823) (lf 3424599) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304007577741) (lf 7379454313390888255504) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235091) (lf 954842291477438480) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 7895918115857467949080) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7822320307239519846454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 1212436) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 7379472335485979164702) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 81372987424776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986683961) (lf 127556503011396) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 130857453863016) (lf 1204359)) (node (lf 1351717) (lf 963864884029186092) (lf 1351717) (lf 1351717)) (node (lf 101717107875993) (lf 7822230222052832739358) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804653068487) (lf 8707610875103090622472) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 92919001391241) (lf 3522869) (lf 130855172161606) (lf 92919001391241)) (node (lf 97318121808009) (lf 954875284275494988) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 6641611587432091074604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 90169349013516) (lf 1843421) (lf 1843421))) (node (node (lf 26939175854089) (lf 3342697) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524477583) (lf 7895990169053459496976) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013063) (lf 900815588220796974) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 7674593210272011567118) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171548823) (lf 954846689523949592) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 7895990173451506008088) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 963875879145553984) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958063) (lf 118757322850326) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 118758262374436) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 963865983540813870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 417835) (lf 900806792127774750) (lf 417835) (lf 417835)) (node (lf 5973401625) (lf 8560226073697495678984) (lf 5973401625) (lf 5973401625))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 1008923977362178134) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 8560117989505461846028) (lf 1826975) (lf 1826975))) (node (node (lf 114910844559503) (lf 734173610343907344) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189333009) (lf 8264961079325340647440) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560226109437932765320) (lf 819754093462863924) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8560172033800502018062) (lf 15638257831) (lf 15638257831))) (node (node (lf 13745439023113) (lf 878307491057238046) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 8265006119719660945432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7718232147) (lf 1008918473160114252) (lf 7718232147) (lf 7718232147)) (node (lf 130857454665904) (lf 127554489745446) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 7674674293757002055728) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 864791188510081078) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559221) (lf 7527046293573482151976) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 7231763265011608305676) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 6715326490739862650896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823844560) (lf 127552744914956) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 963849490866487312) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947140) (lf 954862082686828596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 6493929535256949604372) (lf 7449976939) (lf 7449976939))) (node (node (lf 119309428007061) (lf 878297596123529256) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968320663) (lf 6641584558137745408030) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 5534662808028219293704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 107764488110136) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 7969930289725995352120) (lf 13356032135)) (node (lf 26940786647049) (lf 963875879145463872) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581247) (lf 819747496393097256) (lf 1581247) (lf 1581247)) (node (lf 1827037) (lf 96766418878476) (lf 1827037) (lf 1827037))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 6641602564839673528336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 107761669537806) (lf 1990851) (lf 1990851))) (node (node (lf 810731505810817156) (lf 1008913528579162128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16308953267) (lf 7379454317788934766616) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 7896125297933001785398) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 9002758786880050085908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1288081174635470862) (lf 819749701120606252) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 3825655833) (lf 7895981169550786134046) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 91268592222216) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1605700) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1949806) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1008913530458210348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288604825) (lf 7379517371482252951582) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002144061571222) (lf 7305703361494888349704) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 6198790635083801870468) (lf 3506487) (lf 127557845188696) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 1008918473160097859) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115624272048) (lf 783720898397323308) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 7674593209172499939340) (lf 1826911) (lf 1826911))) (node (node (lf 44531361882121) (lf 3342703) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7379508356586416799760) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 7822338317239982850094) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 7231916388498450808846) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615985488019) (lf 1008889885857701912) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460773) (lf 7527082313574408159256) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632502259728) (lf 8265105220901695832128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040960209) (lf 114360215797796) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 129753378816036) (lf 11074084997)) (node (lf 30239724216359) (lf 1008913530592428078) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548459) (lf 7822338308443889827870) (lf 1548459) (lf 1548459)) (node (lf 5973385289) (lf 8781623031379431981064) (lf 5973385289) (lf 5973385289))) (node (node (lf 5167521805) (lf 3195205) (lf 5167521805) (lf 5167521805)) (node (lf 15771984011) (lf 6641512492847125954576) (lf 15771984011) (lf 15771984011)) (node (lf 112713432342661) (lf 7822239236948668891180) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 7969876222341210996748) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559497) (lf 774708755769425936) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605713) (lf 7822284257551779889168) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663051) (lf 864790089736650804) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959))) (node (node (lf 48932092846103) (lf 89620801503262) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407757334) (lf 8265042148516679974936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 963886874261880910) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 135251071254566) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 8560172052492199690288) (lf 2617434119)) (node (lf 1384489) (lf 107214598160438) (lf 1384489) (lf 1384489)) (node (lf 1548469) (lf 7084333443002902364200) (lf 1548469) (lf 1548469)) (node (lf 1008925627905638600) (lf 8707502790911056789516) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 918828891648401540) (lf 3244369) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307602444) (lf 711647911196475408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 81373390077966) (lf 1892581) (lf 1892581))) (node (node (lf 3556974613) (lf 900827137522073616) (lf 3556974613) (lf 3556974613)) (node (lf 11879686289) (lf 8265105194513416765456) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 8265105214304626065460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667668) (lf 864783498371137576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 756691604051656734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 6493893499862860808200) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 127555697705016) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133315338247) (lf 3506477) (lf 108864805060676) (lf 40133315338247)) (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 114358605185036) (lf 1827019) (lf 1827019))) (node (node (lf 96217938911371) (lf 3539291) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 7527046280379342618640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852101) (lf 7527091332868290822190) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 127552879132686) (lf 7852597349) (lf 7852597349))) (node (node (lf 954862087250813060) (lf 810731500307120152) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 6715389545532692463640) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 8265096208204882935862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941677) (lf 8707691946493453205524) (lf 1941677) (lf 1941677))) (node (node (lf 104464276177038) (lf 878307491996762156) (lf 104464276177038) (lf 104464276177038)) (node (lf 31339638497305) (lf 7084333437505344225310) (lf 31339638497305) (lf 31339638497305)) (node (lf 103366625961301253300994070) (lf 108860778528776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16376496316) (lf 134153707094086) (lf 16376496316) (lf 16376496316)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16510730430) (lf 129756331606096) (lf 77978150488493595035746308)) (node (lf 303139) (lf 918841537910636588) (lf 303139) (lf 303139)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 134149546344456) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 129755526299716) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 963880277192015939) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 7896125290236420390952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321741) (lf 1146892) (lf 6510321741) (lf 6510321741))) (node (node (lf 783713206245908618) (lf 3473761) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026184060967) (lf 6641611572038928285712) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 6493992582353198022670) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447049751) (lf 878307490654584856) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 6641611576436974796824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 7896107289032050409536) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 3227913) (lf 6789149506826970382372) (lf 872488965)) (node (lf 99517145063557) (lf 878307492130979886) (lf 99517145063557) (lf 99517145063557)) (node (lf 864792845495894168) (lf 7379562407478526738462) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106603593) (lf 7969876220142187741192) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 8560081976655523119240) (lf 117660831105102) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 91268860657676) (lf 6376054815) (lf 6376054815))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715618958) (lf 8264952072126085890064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 1008901980485697582) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 8707655914397899292686) (lf 7449927751) (lf 7449927751))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 7527091320773662916632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 954873077803106376) (lf 14027432081) (lf 14027432081)) (node (lf 15906709713) (lf 135250937036836) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 114360350015526) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 98961281540148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 1008893184392675358) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 8781713103371979554824) (lf 5973286937) (lf 5973286937))) (node (node (lf 95117487743115) (lf 3391821) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 7822104113566684741648) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025179345) (lf 108861046964236) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 936845489248239752) (lf 878297594512916496) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 7822320286348798918672) (lf 97318524526737) (lf 97318524526737)) (node (lf 1053954476615417994) (lf 900818886755680308) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 8707836058382994440206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560971784) (lf 963857187447791646) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 963853888912998424) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 114361021104176) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 7969930285327948841008) (lf 11208302727)) (node (lf 31339370061863) (lf 900827140743299136) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592287) (lf 7895990182247599030312) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 6789068428839538032652) (lf 778333) (lf 778333))) (node (node (lf 43433863553039) (lf 3539285) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125925) (lf 6420223621556246741008) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 7674521152677973508110) (lf 1925351) (lf 1925351))) (node (node (lf 5704687637) (lf 107212048023568) (lf 5704687637) (lf 5704687637)) (node (lf 7084346957107568115856) (lf 7526983234382605828120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854109071898132676) (lf 7896071254737473241142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860736556) (lf 127553281785876) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 156136825651220) (lf 1008898686447255592) (lf 156136825651220) (lf 156136825651220)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 8707502788712033533960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913369) (lf 108864805060676) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 130856380121176) (lf 1335429)) (node (lf 1368227) (lf 954857684640227372) (lf 1368227) (lf 1368227)) (node (lf 101717107974297) (lf 7379508364282998194206) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 8707601867903835865096) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 92919001325703) (lf 3424565) (lf 8707836089169320017990) (lf 92919001325703)) (node (lf 128105521160359) (lf 112155421147203) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187618913452080) (lf 1008898681950814248) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 761933) (lf 7969732107153134878732) (lf 761933) (lf 761933))) (node (node (lf 9346855575561) (lf 3178857) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169894) (lf 7527055287578597376016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135754527527676485877768) (lf 7896071250339426730030) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 6494001589552452780046) (lf 15638241477) (lf 15638241477))) (node (node (lf 100615582834835) (lf 918841536568459288) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 7527055291976643887128) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523123217) (lf 7896125303430559924288) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943791) (lf 127553416003606) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 125905692565637) (lf 95668451000366) (lf 125905692565637) (lf 125905692565637)) (node (lf 499755) (lf 7896071241543333707806) (lf 499755) (lf 499755)) (node (lf 53332287348761) (lf 8560181037701221892104) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 1008922871206674499) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 7822230229749414133804) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 9002803818478277361676) (lf 15101321375) (lf 15101321375))) (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622125) (lf 819734302253563920) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906121) (lf 7084369478396991160372) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 7305793436785970806798) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026202252887867526) (lf 819741998096760862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 864774696573861912) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 8265105225299742343240) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 108862791794726) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 129753513033766) (lf 1006706695)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074925) (lf 6420241649148895789096) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 6051171644292049518604) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 112709673787525) (lf 3539277) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 6346391609265000529936) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 900814488709169196) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 8707836057283482812428) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 7896125277042280857616) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 7822338320538517733428) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 130851414065166) (lf 15638241449) (lf 15638241449))) (node (node (lf 119309428007063) (lf 774711505823563816) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968418983) (lf 8265105198911463276568) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 7305541231908302716936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 130853695766576) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 127555160834096) (lf 13355835527)) (node (lf 57728185999399) (lf 107215269249088) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 7379508369780556333096) (lf 12953575607) (lf 12953575607)) (node (lf 778315) (lf 82472767504396) (lf 778315) (lf 778315))) (node (node (lf 43433863667727) (lf 3473751) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 7527028265980833103888) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 7379508373079091216430) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190661) (lf 963849490866397200) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 8264852997332330070040) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 6493992585651732906004) (lf 15906726061) (lf 15906726061))) (node (node (lf 1288063580368977934) (lf 878297596391964716) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362543159) (lf 7527046288075924013086) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597337) (lf 129755526299716) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1900648) (lf 1335431)) (node (lf 29140078370853) (lf 963877534184423468) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288703145) (lf 7896017198347805163550) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 91268592222216) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187435657) (lf 3359031) (lf 118761215164496) (lf 110511187435657)) (node (lf 101716168319113) (lf 963882476215304259) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118384) (lf 6715398563727063498796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 6494001588452941152268) (lf 14832804045) (lf 14832804045))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221927) (lf 8264925050528321617936) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 7822320302841473335342) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 7969741115451901263886) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615582834823) (lf 954870333587488792) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973625493) (lf 8264925054926368129048) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1008911876090347584) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 91270471270436) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 963877534318641198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1414164371881738282) (lf 7822320294045380313118) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 53332287332425) (lf 8707800026287440527368) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 3020005387) (lf 3522881) (lf 3020005387) (lf 3020005387)) (node (lf 15772000427) (lf 5829855753602429288464) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 9076626823570268815372) (lf 1843297) (lf 1843297))) (node (node (lf 97316510998665) (lf 878288798419763216) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622097) (lf 7379562399781945344016) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 7674737325460087685134) (lf 16577847527) (lf 16577847527))) (node (node (lf 31337759301653) (lf 900806791725080606) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 7527172385566955733016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 129757943038128) (lf 129753513033766) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 8707691961886615994416) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 878307492667850806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559213) (lf 7895981175048344272936) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 7305550241306580729868) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421184014633310388236) (lf 7084261372214724771856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 918828887218683948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 129751768203276) (lf 876645) (lf 876645))) (node (node (lf 3556941843) (lf 900799095143424016) (lf 3556941843) (lf 3556941843)) (node (lf 11879686313) (lf 1008885487811280912) (lf 11879686313) (lf 11879686313)) (node (lf 100344237589254090412032012) (lf 963869282075787316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 7969669061156398088212) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007049) (lf 810740302842593320) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 7084306415907579953182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 78074452492296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3375405) (lf 7969885260326791331908) (lf 1122313)) (node (lf 57727649128485) (lf 963877535526600768) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 8264961092519480180776) (lf 12819292335) (lf 12819292335)) (node (lf 1810643) (lf 101164465455116) (lf 1810643) (lf 1810643))) (node (node (lf 87420906365063) (lf 3391835) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 6715389541134645952528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745223) (lf 7896017207143898185774) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 108861181181966) (lf 1990819) (lf 1990819))) (node (node (lf 954846693886673028) (lf 711652308504789016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929043885775664726162) (lf 8264898033328603856920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 8265060179407863906358) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941733) (lf 9002803822876323872788) (lf 1941733) (lf 1941733))) (node (node (lf 10551960982613777367054) (lf 878301994438541356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953542185) (lf 8264916051025648255006) (lf 35737953542185) (lf 35737953542185)) (node (lf 47834326425623) (lf 96766150443016) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 114362497499206) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 135256305746036) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 810743593928343587) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7084382990303170461848) (lf 7527091324072197799966) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9076770979996205891734) (lf 7969786148149640167432) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 7379382255801213173892) (lf 3522871) (lf 129756868477016) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 1008918479804039244) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115490054320) (lf 7822203208151649861676) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510338135) (lf 7969741114352389636108) (lf 6510338135) (lf 6510338135))) (node (node (lf 44533509398541) (lf 3482023) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010555477762724118670) (lf 7527082309176361648144) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 7896125293534955274286) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 7305703364793423233038) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118208171532435) (lf 1008913529116033048) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 810731501045317656) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 918844280381472840) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960177) (lf 127554355527716) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 13221568645) (lf 3162391) (lf 130852890460196) (lf 13221568645)) (node (lf 30239724199943) (lf 819754099167117364) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564851) (lf 7896125284738862252062) (lf 1564851) (lf 1564851)) (node (lf 5973385241) (lf 118756383326216) (lf 5973385241) (lf 5973385241))) (node (node (lf 42334217707533) (lf 3227973) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 7084234350616960499728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 7896026213243641315372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 8560172032700990390284) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 936828446616682632) (lf 774698305241579536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416572945) (lf 7896071233846752313360) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302231115) (lf 7822284277342989189172) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 7969930266636251168782) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759285257) (lf 86866653634590) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957927) (lf 918817892102406168) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1008922871206674510) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1359910) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 107763951239216) (lf 4764917767)) (node (lf 26940786663461) (lf 963870381587324982) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548461) (lf 7379481348182792060968) (lf 1548461) (lf 1548461)) (node (lf 1008925627905638552) (lf 78074720927756) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1171471) (lf 3375445) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 7822131135164449013776) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 954857684640317484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349))) (node (node (lf 5704458261) (lf 918823943845543952) (lf 5704458261) (lf 5704458261)) (node (lf 106114751733905) (lf 6346391613663047041048) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886871693) (lf 7379562420672666271798) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 96766955749396) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 972878684850667656) (lf 878307491728326696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 7822176178857304195102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 7231763262812585050120) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 114362363281476) (lf 22541666230281)) (node (lf 31339370061833) (lf 918844280247222339) (lf 31339370061833) (lf 31339370061833)) (node (lf 1564847) (lf 7896107275837910876200) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 118756651761676) (lf 1728715) (lf 1728715))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 774698305979777040) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 819750794927980590) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 129751902421006) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 819744752580083736) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 7084324427007554584600) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 8265105215404137693238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 118757188632596) (lf 15906480301) (lf 15906480301))) (node (node (lf 122056462221454) (lf 900814494413422636) (lf 122056462221454) (lf 122056462221454)) (node (lf 3825639465) (lf 7379481342685233922078) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 114358336749576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376365244) (lf 135253218738246) (lf 16376365244) (lf 16376365244)))))))
set_option maxRecDepth 524288 in
private def p30297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44668a4890e8c430c1c122461f8c3e19ec310407580ea44628d3c64d234b16dc30e51518f721c6437c50c78e32177c8a849138956431a395c72b0bf2135a47fc913011220ae47f882a87bf1cf403484e287bb0f7421f83de9063248c41851a3801a00240d451a1801206aa26ec4ad09b9467e48d8842a33b0a8429780a2a33701bc27046cd8d221aac366510380ea440a8ccc1950d6618728cbc675036311ec40441ad836200540d65195a32a465c7cf82791fb9465e13e82831f3546567018df904f637ca810d0211f520e147b65193841a010c118519188ce1a8c408518f881210145cd518d829a05d28c5c6950b521b428c4c439101521ee48f887aa30f0ac418851858e3a08e28c1c3d5079a0a922eec5dd0d01460605580d4a2ff1abc10143c7878e0f0e1e18444a2fb11dc1eb517b9156245210dc20700620b4410d5179815604028bbc7b90fa94386870868084b71cfc12d5175820a0ad405582faa2e7115c8b8c475093545be2208808a2db10f422086d586a6126a369c6d50cea1b4a44dc927113545ae17a82fd056a035a8b4c0ab01ad459e2dc87c2a2cb02ac081516384220ad4012516188e212528afc0170df1135625284d489eb00ac27a515d894a018426b4921923624828adc20f0e761be28acc86f1045455e0a886090b81219e031914089eb081c27a826300a6086c0438867125620928aac86f121d230646089291045454e00a801b0205238e49388e2a2a312ac292803f0995453e37c87bf0d0145362328486a297240c35f4925889a122240cc819124912de25184b6a29324a44605147a28e45247da825f1f3d452613b826b1f2d451e7cc8fcb04ca3eaa8a2c2070435450e032809e8f771eec3405141856602bc080513fa27e047c0888ef8a27f393408c8e7ca27b1f4c3ff513b829a05da898c53f0d0e155a102c1950d66081206ec6b50902202a06cc0d900160372897c597024d432623c90c89023204435f51258d2e12ec2b4510d8d621f8c4045009900e0f2c1934f8b88d606040f94b7588da03bc0fa48498f9e1f2c37c48138d82204624587f19212242c45a47eb88ea1ab4404873708b21a54400875702f91d0635684e588ea202a26fc5ff093f23b442e449d8d3620020bec7ff10021ee438986f882f305e4006817c814b127c21c849c8147029400480a2862b001c4098810851b1d742a3407d80e601f2084c927109101f625686170e7a139203dc47f1019013e38784c4809b01440298055009e013408d807b1dee3e2c7e28faf062a083c89b8ffb00fa1cfc7ff87eb1fae0a2c1e4825280fb44dc7fd820f225e096c7eb83d50fd63ffa03dc11b021a0144029804f009a12b403d8edf1f063e1418a87410212139488686b308f2080203dc11b023a014c027804d00f63f1c77c8fb1062a1d0489b910d225e40141ea8fd90fd6402203dc11b00f601e403e810d00a6013c0268b7509be1d04892912f051a44f489b87f11df90a363a0912f224a0c5414687f19df61fc4779512f841e44ea892c4ad22492dd62568fab0e8244ba146c20f0e820c5477e8517051a2dd4898513da21a1d042568109034e139289dc28b079209625bacb7504b144e623d8806a26f083c39a828d04ad0c660578319020144d61ba8444a2671a5c2b65131895a145c39984e2a2530db41ec4b7583362dd226fc04d09be44a47d944df895a137a894c04d22523ed4256913309ca1cf48985133809a44a47da861722631fa47de512fa25244842728fcb0a2a185c7e487e91fa144b638e804b099144ae49588668c1f1ee43f244df8c1e145426f51298a2e449e3999120a24b183c28a84e2a24712b426f5121895a138288cc4ad2231207e43186c1103e243288ac6a30d52338a42cd11510b1447e2be911d9036217a88dc25b0e761cfc40651198e82138288bc20f04b5234635086890afa1b044689115925e24020b8c16d02e20092889c2b30649444634b85e8a21f12b4272510d841e1d0412d510b8efa0be2884c4590935441e49788d0907b246c41e49179246245a44ac81f1129441622e8800917b24ac45e51038e820962474c92f11d1235e41c89029037206c46b4879925a21e2880d1010c0923c648588f091db2064476510191e2242c44e50ff8d3615ba87ec88f124e214287dc19503bd43e645e892b122143de1598320a1eb085c7cd50f3883a1252878c21104261112877c2b305f143b622f8785100543ae03180a10016040a874c4632195439e40d8837024d213e4578839925a213a40ec8b5024e207441c50e588463f02871c22108b60bca870c1510401437e457888d925a223286ec4af09621a0286dc3690715436631485b30ba1435e2d985fea1ab0e3c86850d386da4346159845b0889433e1e6880c9043208447485fea19b0c4421a83b8a1970da41dc50c983260802863c71909954316432886f925221ba861c0e31de1041e0838013021122de40f88b6910b207c4424197882a023c0cb81de9103247c440487f925e21fa860c14d004942fe2db85eaa17b22b485dc92f10b121864858860a173105c85bc455092942d622d82f4a1671194226832f091602ec45a81e92163207442a50af817607a4856c1272157213c4968834891f1a84360448d891e10ac24650a98d1211340f350a78d46119c0f950a581360782362c5410acd1b0e36286670d85) (ReplayFast.packedGroup 6 0x115c1ad9170a4a71df440052518efe034417c524f918e156288ed11d0afd493635790c8a47b116491e524b8c5a1b0a924c73d09b9491e40087610ab149160ae81e6a487110417a5241816a0bda91fc475093148f61a6923b88e2126a91cc185077148de1b488a0a4571aac9155235a44a155a919c44f0d16030c918c16703d548be32b86910d9d48b691281eaa45719243675229887a08ec19052278e6a0952442c88511b148964658852a4471c6c11952218a8e1a0290fc839108d42de237840b216d48760bf87d707b5486e124831ea433206c2be52178e2208ca90ac46f08261262897c0bf01c60cc40fa912f242720dc42f49278a3a249a860c06b21814846396824487ab1f541b683d4925301b4494520f8e4a4836380874680df01bc86947bb80da1eea38ec8a110ee0b62305c71d0c15482e3598202a413002411b52078f7a0dda1e4c07107920962902c8eb0bf5480e39184fb00562456380860692271bbc36f87d492130a4c1cc82368c17012c2654027804e1c8408e8607922a021a10ec60b0c0e1a020b5c16b04391356390857309a91486387852100891ca60248912808b011448446218e52188228bc7330a2d48062a0875e907b0db41ed416b907a05aa28bc517233547fe16f84449183230404251fd905e03128a1c1cd228547ee01a8383043947e638d8236a3ef116c87751f581a215aa8f9c173217d47c60c791628b8f171c25c4ac58b122b128f7c71d046d47b622082f8a3d700fc29180a0a3d31c7411a51e780ca072c04e51e5807a08c28f1d12b12221d1a881c0690a3a0282435c069220520f641e886a8ae300fc29380a08ad715ac33c857087a71cb4030886f07a60912494c31d0e76445a3ddc31d1251017e02f87baa3c3104c24a51df90ae07a216dc2db111321ec44451dd8d7e229448151db86da0e828ecc37522cd179615d86f8899b179426648f984ce23e28ebc4730935475623d8444a3a722ac21351d18d2a1fea88cc83921510f061e081ae89ab446426a51cf8902473635a8202a3970c14122481586a2050a078c81501e1471601f91b98e1e13228a8c7310ea544c623981fca2370a4403380a090632c841fd8b3a902b20c440a460d8c1a135a2b4c5e90cfe15a20ffc6b503fd22fe46e88be9227179448950f980d2448a493c069124d43a64b2858d12e102ce2a180b2a15f3bb40898e70a01343e43ad4bbb8eb61bfc01a8911117a12e2497c62d0c8a2eea496c72309a924ae38a84c892531cec12b49278e66138a1cac1b90729178e86e85e2924711ec804491f88a642ba485c20f2235242625591ca91fb018c8e248fb89564542395c4a50e5523e603091b88fd71fac3a048b98b1244c210cc2070431087e103821e843b081c10e424187c643a2104c2090481135e25284d6848b082412242438412090a44fc8b9113d218e45c886290af22e442b484b9172212a41dc8b91075229e48588a691ef242c48448e592162392466c90b1199232e48f88ca918b247c4624875923e21d241bc91f106d223e493888e914b24b44524817925a205a463c92d118d22a649788a8912f24bc44b48dd924623721b5c92b06d5203e494880e8ce723f433948f591f219ca454c8f50ce5229e47d8672914b23dc3394437915210da451c8a5086d22264538436902f228c21b436b91120daa003c817000d205640a8006901f203c00346cd8c921b328cec1d7233946be03091ae87bf12b41ef519b895a466a8c2c20d2309086e382821aa2af12c48ab51898d5a4622146c4af05192dd63548b74809f12ac027431980da0c6215fc211057d095e107825684ab083c12a4547895e151a11cc20d047108de1068236846708341194235841a08d2129c20f04a5131e25584c6899b12ac26644e3895a138a1bbc21306ed170625885c08463083411844c989561322262c4ab098901ce39e807285c70844171510d88f64432896c4ab225943b634d90eca397158c26451c9888611041ec42fd831a009217bc2f7087a0bf28e3c5132241471614d81330139470e0ba801b01a9470603490d38e724482189c715062522ae23b90d290ab215421b890b115121ce4558872877f0efc2225155a2aa1d1a8dfc09d0016041288cd1190e8d0f2e10783ca91c324b447051bd909e12123ddc4a52379178e3dd868102a217022eec5e30bb912e625184b8848f0824123475b8dfe1d1a171c75b05c50f5622e844484b701c410783d504b546f62fa84d68c430824310517b80de443a1e5c73f079520b68bd882c80e712b4039861709c5247634b85ea89c312b403484e08ecb0b3c38185530ec91e2e3c588731156247248dc6ad0da1228649788a1086d210e421891b105146ee22e83a0a3730ebc8d750b988ea42e2881c4ad0e66147427045f1841e440a2f6c5ed0cee17c2265c4ab099522ee33f867d0c3120fe23783d7087612521cac0350b8e052425c818b117624a441f4313895601141894391872a0e4422247658eaa1d928dbc7c1088915963d180dc87a70bfc08243138aca1322171c31305c602bc15f43cf879e0f4c2224259841e0962288c7330a221c3c3a951b588fe11121e5c3cb04b146ce251802d097146c641c885aa35f08243968246a35b120435a8808a35712048d4c6b50401245641688ab122a1d1a461c2eb05c21112306c8bd1185182630686090d01)) (q (ReplayFast.packedGroup 6 0x4e9600d81aea7470cfc19b8c68a7430474705539f909623ca9cecdf71f564e6e0338252a1ab0acc22d90d505e5159e25d8566a73302bc15f539781ca1aa40fa539584560bda9c9c2f5071e11129c8c787271f1ad4240880ca71b1f7437c42a98ea20aa29c5c24901360aaa2acc58b0ab14e2615b9200a70f1a9c0fa5385915e20e499e47978f2e48029c1c0e503e94e064568484a6ff22dc245537d81ce0c429bdc18726f31a9c0f9537788b608841ab9341074d4dd61a593650f614dce22182faa6e30c4443f88aca6df0854156536d84420ab29b5c45b26d54d9e2c59366a6d70d24116936985660bd29b3c0bf25f54d963c787930df144be236912ea6c74d849b1455d8d361572044c4ed0111135627984d4a65f1c94997522588a648929a8c34926a14d162399346a6231a7c9a252b188f64ac2126c08f04994c062c49300a4c31a9c988456f8d3615ba922c451248949461ae9250a407116c93051cb84fa480a2e3c0350b8d0f060a783c0925f1904497436b80b2472a105c20b06d54c3e229930ea4230184908523f88b248fa8bfc47322fd012638c8048a3d3012c8f452c188b24b028e2c527238946160259184a6c71ad406e91ad21921cdc3f2455d8aba1a029b0c47325dd4c3e347930ea6bf1a3c8de930ea6bb1abc32b86cea6b71a3c244884f261d4d6634484510c8a1afc46b86c4862744b418982f2a6af11740b987d3074945f6124917c83631ab40d846938d261694365535588960cf424253538d1a4b7299ec68f26794d46125879321ed4d3e34f86890d7d137e26f81f2a69b110421c835505e94d2e0fa921302514d26353818303e54d1e1ac849aa68b189486b521b88ee486a345c53f0d1619ca9a1c19308f20f5a9a0c4430876088417a533f8f0a127299ec0bd03d1183623f8795100d12e63548809100a11843c3911d03e90eae21a8463075612121dec463065e0ac4242843707570eac1864089805a1bfc39183bd0112209441188bd229212e431484d6877b1c8c01686ff0c7e18d430684b887770ef421883baa5e31aa488f81f0899b1a942d992f10bf9012602484cca2ab3c1c78782631bb9135603084d4848b4554122533b806e1c248a2515f8032457a8fdc70923f54ce60b3815f157912de37f84b69213066c0ee43858e3624220b5c707070a05aa99bc1390072028299ac263010d4cce32d865109b94cc60868106917f22fc25b532f8df609c43a3532da17a12222b0c8af0909009e285870104fa009a2a5c54b1151148e38a803f0a461582995cb4301862bea994c41b05454c9e8628620873f011c1cf532581862bca416c02d1059480e02a9202a64701248c644d780aa135a990c75722b5230625584ad0a6d1cae460872aa63f08ac179531d8e2a147c2b0c5610991210e421818aa6372bec05e8ccca633431410d460780aa1bec14084fb0e46181a98bc6a325c120b6043882d0eb514d604c87510a6945668ac8086a62b119c24453138b5a280a988c18303e144f634c845d22794c3e06181e8a61b092420a82aaa44b162434380c303d24894980530b8e2a1c4c2f35309913622c2983c75d0d014c16108820f063d1b163449244834b067c0d2802489b316843bd869b0b6e192c25d84d90bce1b1442453038b6e192c2f4439f873e0c9a980c6870ab14bfe3bb876b0df14bf63e687d10df14bee19d807f02554be623c86b3034e080297bc6e90dba1f5297ac53b0a661ccc88752f38d124b72978c57d11df206c47752ef8d66065410052ed88f2068c0fe456f8ef615ba975c68925ba4ba646b86bea5cf164435092e58d124b74971c8d70d8120ee42c86c28a63049c41d890c89b31d2426c8530a5c307d416ec8590d7d0b5e16e842f05ad4b7e1a592daa5bb114c05d81e8a5b7092419152d58eb2151a81bc44b065e4b52707ce0f206e09c481452d9812a0d8c0a343278e3608e2126c415049a0a8a191c32708820c8a96bc32d25ab0ac416c52d38ef6159a968c24907b94b3e3ca92caa5631f8c95852cd87f60fbc69851c984924724190525d87f64972965c47f10154b2634a891aa58f1a5494252c588ea4ad2961c36903ed4b0634a8800a57f1cfc12a52bd88b245c295dc36122e1054e2df8152a51b107494652b988b2485295bc45910014ad622a841909314ace0368252a563066c1ed52af8cae1b4a956c6b109c94aae227821707fe0e32954c471069a1252442c311110a15fa38ec2b10e394a9e3df85c0a54b115424c52a38f0e1d02950c0ef03ed4a6e94d8310a53f1c5c119529d902e22641da529b90c2220a94cc23d06194a5e1b29170a52b1694349891aa4571a44915529386d20fa41c4529190fa42c40f5528f90fe0c42946c36101494a2e3bd849ca51311c41a7849a8ab314fc2ac52878b6618a42ff476f8ef21dbc37c52858b5e246a941c3f72299478623791e0a503104424a527f86b6029293ec4750929031e06680c6a4f70acc1a3847f0649031e06380248adb19f42b652798fb2090293bc38b112b225447352758d2a49ce35686cea4df117c93741f788d61a9c0c387d903ee0ee4938c89b10b949be34a9252a4db1cec12a526b8f2a11fc190806d064949a610a9240a4cf16ec0a9526590ae239a931c45706b6126a930c2210745497e2db861aa4bb1f1c3f9525b8b5e1b4a92cc53f0afd495e0b983a4a4ab) (ReplayFast.packedGroup 6 0xa94151810d029a2ed41fa8fc11f5a0c141838ef31fc21e6c3a88063286a09b601c809e829b116c24a8d1102de088415282a314fa0434049808f013636241368c312782038c7788eef1de60c1c1d78f011dbe1e6c0a6944084db344408692ef1b3a249c6cb80e70b1e134477b8ff70f4e4e9a0b7c45b092a29f40868c7b066a4f2c7e08fab1ad209b41b683d71bee01949f8818f02dd0e3e1458c7b1a2208ec12992b300e207f461880e3071e489a70bd43f1c2d23f60318101001623f26eac36d232a0db422d819303464fc489b43b19baa505c1d88f02a877038c03f84091de637e4031809d001604026facdf504f209b47cb4df59bea09846f951ff847a51128dfc89710993bae03191be9dc747fc1d04dd59baa3b8c1418eeaa7e3116c032943b013946561ed873f27e144de89b91ff232950ee115943aa89b0fd45da544b80720bcaa0ec45b093505be22d8445283a05bc8b15449a4da4afc403544780ce0962a22c3f31f59510e1a980a4a6d73aac70f810f1e451de63bc936aa1af18ac86b5441a2c60bd2323c0810c8e071aa1fce1104ca3912a1ec4271fc950ee01d83a0a75b4fd49d653efa7de100c1f68c76a7df2ea41f58b7686df1ad424093ee829b0dbc0a683a0a19b1ad406e91ad0402080c3c387d702fe037c86654398fc620323b4c39905e91d9e8de81e28daf1da436b8766a40310bc242476d8eda4802a1ac22106ae0bdaa19c76105b150c63bf82f6a85b038c17e53d7a7fe4cf29e2d1b126794eee86e817ca75f11fc3cc83210e7e4e3a12dc4810d6a49b412d938ea70b4e142465115817a42b286ad0d5081e4ebc455847706da04343ca94270c1a4b2c3ee87e10cea1174945880121e2111406c876b0eee4bfc15c915f27ca273455581030176039472650d5a22a4eec20d90d527be0f84a1393d52789435608690d4a777445420d83e1277e4e8c9dd93c5a86622bc41c845d227a4a2ca1853bba22a106c22d93a3277e0f8494593bb2705489e9e292271ddd4e0e2268485115a22bc85d8839267a4e0a9d7d11506da4f5c22e810d275e11ec0c980dd088a07fca08c78d27314f5e88a836d021a116c3be928b10021ff4a1a87cd0fa24f5c33a845b08f6465c40590f10f1a4e349d6840513d54f5e0c9934308f211141ed873f056e457c12b5115a85a445422e844d0f2a037494593d5282246c49eb5115a85a438c22e928b021a509c3ca860d259619d435887ff0f9a1f9439f8731222a0cac9ef82ab0f6a50de04d85b0a22b118c1f7810d01b250cc73b88ad2176445405f9382a1c704341a482b3284e1e549ee926b21c64ee2a1ac45d06ae08843be916b268205bc1d05433889a1212a18c44d27624cf49a98cdca75b04349d653bb88b6043424080dd235a43c43c687910efa1ff43e687d1277550b69df942d1a0a117419b844d227a122c6be88af0d1a20e496e9411267e3302a17c44d267950b61f78fe4a857073c10050d586921e54a1590d5277150ae23e834905661e54935938f079643da9fcc467272d44565fb911527f150a641c833d28414f761a482b308fe1e5430693dd0e7e43daa13c79501b915b633a856c87670adc22242fda17621fc1d988a08323064417e542580c60282a11c4d11fed5086457848aa83f1f5c8d651cd8902037c8e6541d88b611141d0822b22c5439e873885e8c0b507426886710c0950762c784d10af9506e0838ef0a1a311b40fa40ff86de434207ec0ff01f94e1e071846d270d50669a1819327e34fc412b54179de64acc7d65415a06e504e43d8852a75b041c9d68ef2a8234cf46bb53b7a76e03729ddc7e5277608129dbc4810d6a50249db540f86ae3f02a06c20301564eaa9dbc7910f1a116c24086b504064eac9db80ab08b61de411682faa8171ad48645409840602bc9d55383988236d43549382a7af30946bc86a9184a4f5c0fa54078d523e2aa02c40707de2ea2a01c40507de31daa00c7c50fe54ffe427848aa7fb42f4245538b8ea20d2c9c553fb897615aa9c1cc41270636d29fccbf72706338a9fbd0bd03e94fd6202840716ed438e8b290e2a7e711942338c08834b0694100490b8a864eaa12dc25b12164fc603681fea7df242c03691cca7db06140e153eb847a0fac82053e987de30922f2c443087a17929f3cbcf030e2dba07ec0fd0049438610090e1035d1f0e5d48d7f030630921b8c3710f854f9650c8a1d0df14f8e1b78024a5372dd4236929a87670c341d981eea7c342ec0fa538d8fc24e329efc33f067a31629eec32127a20c929edd0051f3a09947d853d99dde3bb41328efc8bcb43c42f28444a7af35e40728c24a7ab119c2318c24a7a70cdc19e8ca2a19f433c10053bf88ca4efa9c1c46727054f460368258a79f213c24653cd9a2231ec19a8ef118f634446b492b3279708f419a8faaa79308f477753c78aa63c729e2ceed1dfa09f41328dd727363bba9e1d13f1cea3f1c0898ef0a78345048bc90e2a77f118c68253bd823a39d29ddd15f0df2007c08253b988fe444a86ac10708fe0acc86a926b22c94ede35a848104064eac878801f015e1be49dac37108894ece0c381eea7634cf46dc53738dc21b743f243a7a6e60e9a9d7c107275a3c129c9c45b27254eb69d68d2701ca30229d6c0e301ce311a9d5c201040601ac08253a9a17a12129d3c06322e90e3e22d838f23fd))) (q (q (ReplayFast.packedGroup 6 0x228e44788a286ff0dfc169547396ea338a909d21310a151c61fd8488a38701048e1546f86e645f2a08c46326a90c6e18d9410a8db1044052437b909a214c450887b086a0dec169483f832620fa161c2c3086d51ae1b98444a8d31c4417b53fb8b424fea892d1110cfe449286ac21721a9519ea338240a7a31cd49e85467a6121212a32c4510d1a059c0f3546388c6122201dc03b02e94dee235937aa8c30abc17c52bfa57e49b4406545f9072079a8f7c04b23dd5176428888f070d516e0c28d2ca4e3061c35383b924e207ca8b0c34f22c15166a2c8d3707ee35a2a2cc3e507d6350aa2bd0fd0715515600680150139514e17c82f5008647e2a28c01d001e035a8cad1951fb9513e25884ab0bcd513606c8e86a88b045c6fb544198622ed40c08d68a87f11c41a79108a87711749454e339e7e3b240878e32a27744ec9e6406d864a0c840369164a85b007c00880d4a83711743e986991005433e35a8795219d5016a02941aa83b134473d5405a80a5132a0dd4051ad1505e2318484a5f720dc97d5413830a060462646ef8dde1b9c3f253f58c9616dc888c4bb22214fc619d8c7aa5974b2c40386b10e7e1f929f7c73f05554f4e108820f06414c160819304a79b0e848e98234a76f092c19141a38b6e192c34b84bb0bcd06760d1819d00494e4e2359396a7070c9418f873b04b10126024810d27264e0a9d8c00902094e6e35a93aaa7071174024928b27063a1a9c9c45d251603629c1c0bb017a33729bbc63f1b854bb634d849d0ee24f2a91cc83925b9489e3ec9238a43f112c24552138212070a8ffd2f90cbd2a6e54d8a9f0049474e1d0871b074945e62c585951b5144de9e991371a213916353862b1c89375609182d3110237528add213024544de19b833119950b66a0982d8a1c701ac0d450d581763f3e15882d29dc745e400491809bab098c18649278fca4e3a48bc473254923f63ec85b30c52061c2ff48c386da4ac2434c36124f9211ea16884c8ed3504c16947138e261c343d747638f1a1db236cc2b110f60b4a36bc77d1005137e203899e87631ad486e43938b160b7e073812680931df41c990ed021a0124110845b06ae4ddc16f943487271df422d933f07250e6e43489170dad0e4e02487d10f9a0434110845b06ae50d417a916b04220adc008803925fa1d2c153915b0f610e3e427848885bf01048b5425b8fb216cc0a6c6a709bd01263be814d0692116c02487fc838f487c0e3421f8d1a47fa024c45b267e1da4024814d021a087c1cd87d304b60cac1f093b727e64e0a12dc42707c2043463d8bb51b3601fc31f868d02be071c6f68f65108e028c32f852b10724be47b181e511fa044c76d421f88b61ff422d933f0ed243540248393073231ec688840f1ad208f40a6845b1b2202f410f838f118639ca10fc44105f6120463d8d111ad208f40868c3101c6489c8bc800922d1053610f814d00921da48e9421f8efa1da49d1814d00920f8422d82df043e43b440186830d321234457883904b5087e3b493a30092053421383a91f9a116c1608379021a0e6c3e687d107323d7c7cc80330e0a087c432886910de245c7e68f990e0a0bd415b82f705821b5c3b185490db21d548b58fcf002200e48ad8df71f56098c029824685bf0534024876908b6043463d8bb500fe37dc16f90ed1006364434c80bd1b3639d40af892700724e6c7af42df87361f4c7af815f1b3505363be876921aa0124207814d1a2244dc9e6414d856611fc9c94049829a0d24024425b889a4ec40f3933d02be2f0a024c14d0ed2116c16083790efa0ec412d8dd506da11144618ee305be0e8c9e08fdf009239da6eac25b0ed23f94433d3ef25da31ea024cf9b00621c1410f8869122e1b5c2a4855300923f5212dc3b1021a1da40a690d518f634444338dd51ad20fcc11e825b1f59219e3b490d5029a344463d83b108b630c407190e306da4cfc4338d91017a230c73b4867821a4cfc6c880bd088a230c16f8e711c9a09e44338dc6876312041d853ad8d1a11348ffc15f03cd46561328fac87631da41d893ad021a31ec5da8d11287630c21d8c76921aa31ec688919518620ec423c91ff1ad146563b490d51a22038c23d90e39a2231ec8ca8d6882df018c033831e829b053445590e3029b1da49d1816f029a3f0486a93f4a79746b406e86b50e6e4eea0b7c76927463f040b793c1a7ea31ec2048bb482df1da49d18fc102de11e408690d51a2230c4071941a82df05bc86a93ee82df4e8c63d8d111ad205bc9e553a3a74631ec19a8d10a4871df492184968ed30d6ca0e923f08821df422d87690ff94e9e008802302ed4e7623984989dc7116c771539b802a05da976c3f308122ea26eac36d1baa4d0a8f8c45b0fa21e0c3fe5195847a0fcca0b5141817a07921d8cc7b0476344423c8d6904aa4afc959825327361cd403883b1226f039c6cb4e458b66137a708ce4504ee3842781c20100d6080a493c03901390f6e3a586f8845745048bc82f8829b053422d84951a2229f40868c7b066a3f040b7836d088a08ac1ed873f04ae01b49768ef101c630c2115cfc102de0db403882570e6a3f2c13d82831f3237dc11591f127e105be11d8255273a1cd41418fca829b116c24a8d1114f229f40b78221054a05346b4836d07b2480c39887b90e1a0ecc37c414d88b61254688816f0442) (ReplayFast.packedGroup 6 0x45029c5c4152715022602a8088a76711ac9d952a5882a4a923cbc2bb0f2d4d76348935ca68b115c9a246c588a21b121dec88307790e562518394a6bf114c9af54e1889a53829f1d3e31201541622981e8a9c7004c00480daa9c30e3c0f454df81c6538aa22c467269124962338924a1a3038c868536b8026002406a5073aa0a1b02838c6a3109a20e485d890303ea0464360505da9be541c6eb811b1c99396e9b58de3aa7e378c08d8e5a8c87190ca7042bda88a546c6eb81211df10a0e15e875e84ff09fc14082830a0e414a13fd07104fe41742779062a0e341c42779072aa634204a985541889a204aa98ce272a6238e2a9fc111022a3742a9ec67f0cf217aaa9dc45303cd54e63f8848caa6f154c73e5533841a54caa9ac6410c8a2b029adc45326b554663be941aa9c35384560508d889a07a2840d519210213bc846553384220bd2a98c4ed1c59546627d850720ed53ce34386851a3953a6a7494f3067e5462a79d4f31599190e3218637158d54be19b8c9a976f19145db552da17a487a624c62d0c723122a95c45306724d7aa94c45d25fa200a9ded4fb2779549e1b18144aa4b54945675511841a5442a92d30f15b5207e351881f03e1548ea918943065e24f2a91c33d066e27b2a90c6411b0d547e614930f17d5033e0678024aa3b119c245551ba88a045408c8dfeaa332b3c19c94e8887f10fc8b35195a32a3e6aa8bcfb7202609947d055158c5a2d3aa89d38f090201cc1005511841e0a8aa87c0db028d543641c930eaa173e6c1688fdeaa131c54262437588f61f741ba5507822a04446e355039de63f640898e76821f540ca83810f1cf92f2e3228bca821f043c6ff55078226045c6e3550590b207caa81cef91c9a04746eb54459de251147e342dd8d460b740f95501817653f2a7fc46727ed2f2e3168639179553f60618adaa3ab0db48ea4397996a4bac59441db83b60e5c0ef54f18c220802627d4f1189d53eea7d8e7d023637faa7dc11f0242371a9decfc7277a37daa7cc62d0c723662a7bc4e30dd31ba42e054f5832a194c30d54f3867a2f42a09cb0f065e2bf2575c3311a1d2b965728aeaa7c742ec7c54c5da1e24f8c222450f8e8a143a629c6390c822d1a627cbeb17fa0cc456b4aeb989e504c5758c52989f326462e833b16152b966278ae4a8030f84a0047f78e8a1fda994c22126512f5ea798bd7066e0cfc5e954f395a22b5c1998acc97af2ff419a8bd6a9e353c45f28337159d53c6197833d15a153be75582d1205d53b6351846729d71b0442c81f4a9d32f5c5f5833b15ad539e23183b695e7191457954e5a65a07d2a71c46d262d4b861f78be895d70cb41988aea95e718e45d84ae78d46119c9704ae595ca2bcc19c8ae6989f0cf419b833f189d1fd632287f4a9c318ec5a354c1866e0cf45bc53a580264e92572c32f06662b92a5cc6f50dd61f92a09c335065a2be2184c46d06114f9e987884f243d4d1e37a86e30fa94bb624092eca53f11d422b9346a32747a494f91930ad5438e34c88490ffd0ed63e394b8861342ec44b88a103de0c241da47c3a7ce1f0a18cc319079d3ab6a5b8ead0df1053e0a784448037006c87153e7a8264f9aa2cd45918ee31cc1f18c7a87a30f34211414f87a2053aa41d4832982350aa33c46328cd537e73a8df7021e3bc2a6ed1f9046e1c5c3fe53b180164ec28bbc00b0012040a080c2631ddd006e00d80150201453e86e914ea2bf45dc4044eada2be007c0804e9782be356a6e4c233228d0dde74b8dc904e23ab20a7c14f06ed536e6ad8ba10c563572113c41b044e024c15143778f820dda938c46b24e14bee97d8852a9b31a64400523188a248c2a37c21718f548c63469230a8871074a2152a5831e51ba1c1c4172549069635981a486f70dec1c181eaa34b1acc8d254d7a4464a7c3fe54d59cee464c7cd54d386d252e2a60c48329815346224838aa99f11242258cb2a99b0c041da54cb8fae1fca485c67d12155326158844f102d531e20e80a4870311bc208849885ab21e440b838105a94cfe22f933ea98b0fe49e79244a987119c9969396a983520c2038ba0a6130da4231946326120eda9e2d3c5272d4c1600e8017260952fe1fd84151fc952f622f8444a9770fec246546787c6519aa30c0b528c10f6e3a783daa9731144a2b9464a96f007400b8100a96b041c76d53cb8fb218a43f94919890243c49e5880090e721cc48c46d588ae1b52a59c3e707714f2e3b993caa46f11a491b53ed8c6a4fb2a58c451114552be0ae845111460e1aa56d0fd248952ae228815d28ba49128d3c7e3234d52a60208174a94f1df4a2987fca8832ed4a20815d1f0e468e8d18f609113529c4448d42a94f0fec1f48d68a347468c8c6437586ea0f62a52c3690711528e1a1824908ee43daa50cf05022a382aa4fc01b001a035aa4ec3e7070d526e05782f8a9330cdc9ebc44d27ad525e3a887b0a92b20e4a32549387f20e3c9225491841a083c152548f8a7e162c2bf545782ce515aa46c03901ad43ce23990f2a9171dec3fd54898306070aa43c7950641521625584af285a15baa41c3fb08022ed2a40c0e524c151fe3478558a8fb43f40f152eda1e24bb295dc459257551ee1fd9354a87311eca1c528188de4a02a3cc16728ef1f1c1c5488987de34da1c1c38306fa2224169437b889e0deaa3ac3612211)) (q (ReplayFast.packedGroup 6 0x257453e869914e618e434d8a6b0022007c4aa80d7017a3b4a396c4ad095616b43964e5d895e12ac9694e2f8b521b4a715c299046d132634a84c89a0f341c2bc85731e29341e82285751e35257614f86d30b5e16942d48a8112ba341c05e8e869c53039c7264d078da616942d78011003e035a381c473241513f61b280a4853f0a7c25684ab200213ac7fa42778e0a09da14fc4ad095613f468387031c560a6481a8e291cc6018414f8d071c5638bc12e84ab210a427c72e886510de18843d090a09cc71c0c6838e2b0522412a14fcd070e0638ac14f906c9cbb0b3499d478b859a0162393c7270f1538be3d38e2ba13a38a427684ab210938a62568ff89a0f12b47fc84e70dd61b8c3a984ab201a13b47f54ccf85963b3a5ddd08109f214342829078925313ac27b8e28924f10744f548cf89a22aaa45fc5031c5d1c0e25684ab1c550f4e351846b20e509ce37586f5032a249a01bc4ad20020f4c27384ef2016382c37186eb0f5a3f4c3a987a704ba0a8414c82910f42406c7f28fa91f7e4074381803700c24c9c139478b80c20c1c3c58620905b057c7b247bb869247da3c7c5c511511cee23e82008e5b025c299472b817a48d2394c697289d14d625684ab0a691bfe42888e30b9d181e240836508aa126a26bc4d70d7d171e4ba804914a1167e2a88fee89af1a8434f8aa689931ab486e43d389563fd21e2c4ad0956168429943bf9d923e741659066873f1e9c17b436b878a0efa028c0510e550a963e99256850f02ec5744273859a09cc8a242458e7a23ea10cc13d01450726989894080c71bfc28391b280bf4b346af83e91a71016e2a68703117e167a02cc72d04be0dac862933a805b11643ff40298b4a16bc3d080d91daa00a42d785a501b2374c2d785a501b200b43d0879d0f4a16a48e0839f00b23b5c06c821900c6016c37d8ec71d4e3b0c391806104d609143a382ff1222243c0828107117a452400586af013e017c76986c9050d017e2e3805f1cd60724737428780c61c8c0308747048a243c17f83d3020e002c8a182010872200210cc06300b6086213bc2cd2289016e896803f0992131c8f58287013e1c6434882a503a255442f54059873e16a48e085af0b4a0364016879d00b6016210ccec709da3b0a02dd1c11d8e13b427b8e79007e132426386df0d223b4c36382870bb21a04009854680b316bc2d280d90b52161402d82770e02135c39280590e8e397448882cd2256086226bc70104ee3a8474d82cd0e46478c10c405b8b4a16a402d8ea11cba3a4402c912d0dfe3b0202dc6fb00b63a6c72b805980b2135a02dce5f0df6016c75384d784d60c14122439f8b5247042d785a501b200b43ce84d7073e3b1c74a872301b2161413b87010e8e24448958219059a3b5a10ccccd199e08648a2933b0a7e1a3c2288033245a155a1cfc39f09ee3b1a1cfcec709da0e7c76945dd859a3a3a26bc067007a0a24050439f873e00fc761439f80ce027c32b84c71d850a1e01f809f0cae131a016c7a51d6100a62d785a501b21e94758802d0b5e169406c87a10f3a1e942d485850f0e0a1c02a839f09ae0a043918029022a3a0c2ee8e7280531c8c140805500ee036457d8b4516862bb429f8453054e44b4416868f0aae3b04467860710ae00a40f545dd8df64cbc122890f06624524667892922b9135e2d285af0f42036476a439f89f63b52143c5af0b4a03643d085a9050e3b1c39c90d309ba004c00486ab051a135c2ee8ecd0a0a0e7c75f44d78a0e143426b85dd8d92087226bc6ab1d7a0e7e26384c90bba1c6485f4287805a01dc2d785a501b21e843ce87a50b520a1c4ac895d15f61a5440092c10ff610e421e845d166e2c7419c832f15da2c34153878f0f260c7c1cf884900de39a40b38b46850f045473d806f1c9900b62d785a501b216a403a8ec70b4a16bc3d280d91d6216a42d285af0f4a1e743d080d90e763b5427d872300aa16143c3802d022a0a1c74186fb0e8e243c8a4892d09ae24a419e83311c9a1e942d4831d014a341a143ce83022a13ec39180550f0e1bec3a3890f229224b426b89290e520a1c3dd8e4c92531a94666853f0d1e523c4698839118e22948a085570b662eea394c33d059a0cc47278929063a1eec2088d06805b13ec8e58aed2aca0a1c7488607005a00a47458e630d2a1ca43fd556580ee0ab48968ed70c0e00b4761473b9daa0a0473a472f8e5e1cec15342458e4a0912184c46708920da424283091159558e0af9213043d549e04a9526aac3119c3518812aabf03942c894ecaab30fbca314e318d5e11cc1004e2b9c56557c718508b85a20c2c4f646158c2a492227ed559211641f427e9090aabf41f428290909c5738ac71f84ef210938ae27584f91c555566aac908509d2425aaacc4cf09e25562aaec9d913ba0f8c4eb555b80c6027a99ac02b26694576396915caab341fc275908aaaaf3e6c7d682631bf14ffe9ff90a8aaab1a5c2f3555380ce095aaa8c67b0d9d553e22c87fc834b11cc0d2554d830211ac16e50bf8d22192485f525786da103c92b554b88b24a2a243c3e3090d552623f8806aa8f1ccc26e5545aa72492aaa1c7810f9e200aa38c44928e14476077911caa7f1a7c31686beaa3711440f3520984aa094c36e9208aa0f08c411980090dba096241fc413107d23f635388fca2f3165c8bc51418d1e) (ReplayFast.packedGroup 6 0x172e22f92528a6b01440ea8a7d089a0044011801f00320e1454d868f03ce20e4457852f091105ce01180190022007c0ea8a7d089a05cc2e3897507f6102454d933d107222bc18a852f88ca119c51e94271399102699f948482e705cc1c2c5a70d3639720b9c051004600440b98a51070a2ac49a3817b0f8e3daa1c2c0110046007c00c8a9b0a5e12b43268659156a2a2c1c2845f143a036c55580c328390e16297869900a20044011801f00322a6c40087ff0efa178450e80db018639820b9c45d08122ac40b98384881301440ea8a7d089a0044011801f00322a6c34781e710a2238c29786230de21bac37186f508124f943be85cb151612d429a85d68b9701440ea8a7d089a079c42888e30a5e194c55a90d90a6b1f143fe44098022008c00f8019153614bc16080db081114be14f872d15151026061805103aa29f4226868f03ce20e4457885111c6214c43d84ab1cf212d4545865300b62ad44f590d9067210143e284850ffa10cca1943d5a8ca49942e8431583aa29f4242832b03aa29f437886eb0dc6004437a801f12ea0cdc9aa8a3d27ca0acc99f845f0efa035c17c43018602228212cc2b101de4a6a0eac52f08ae0f5420482590dc612b4011801109560c540bd817503a2075420e829f0b9608dc54587290e5a14dc29987a722d50c5629783d5081250fc51e825914a2014437580190e06298c88b83690a6a10742e589eb062a08f47ba470394a2014437586e30032004420889eb046e095c18a85cb1eee3dd412f8f708b971b8c37a87d50b931a642cec77d256d14d620483e104b2294422880510a6a0c541c54535912642c44cf825914a214d49228683256d14d63be852f87aa10241f0943f147a0964528845100a2008c0088a1d056214bc20e841102ea298c1b48469062a12c6451838a862b12ac25887c50f8e0c54558452f8dc6004411c8a1d147a294402886eb004600644f58257042e0cb48128f6f047a05d42098a62881302941eac32b287e28f412c8a5108a201441b0836506b6552c4f58975143a2a7c86a80bb0d1e4a421d0c79506490d363be936885cb042ca93425984b227ac29a835f217109ae1b090f284b344f412e8023002214d424a817705ca102c531826b147a08f4375801904b201447ae426b804600641a6847104d603ec0fe8703035d09ae375825d003209645318ab1133e18fc0288023139a06a40c08f531eaa3d5c13582690cca3d642978dea85cb12544cf840904ba115402886eb00320b9453182591ee608f49548a3c85cb01442558f7908aa1b8c00886f506da11bc75083d507424f3417282e71daa399c7be8553153d125620c845508ea0d9424a4535809225d2028c15500a22a8c4cf815d070a294225bc6eb0dea1f94250c48125dd0e1625584b10fa60c5634c85ee81731f14a65405b8b5a14d2028c8cf124e29f4761862302aa01441c281d902fe172c54586530cb22ad455885b300b60fec1f7840514a2298c4f5819306da273423386a703e6053485d87d7115a11ec894845d04920e8451e844d0442122c1978a1c80b73b0c4938a7d119e01440aa838503b2172c5458653156a196455885b3021a06cc49884ad094212ac7ea8fd71bf200d42e48055010a20944118827117a452446e844d02b20c5402d8fdd125a12dc352868b0172477a02dca8b0a523f642568fd709563f542ce805b0ae63f7c3cd8fe08b970e1425684ab09ce3adc1fd83ef14a2298c1b6819b26ae19721c2c6eb0dc6025c04a8a8b13d61d4c3a284051fb905a67f385f91fe5014676181d70dd61b8c25684ab00a2294420d89eb02d23fc454541698dd60144528841b0032103c12c8a6313d63b0c0eb80110dea12ac3298659156a1f9455887d91f7a38247f9826904c6172c7e88fa7070a407a028cec303ae073c467810d03661b8c256801900221bd41bc8ed709ce196478d8ab10faa10543e381691c0e3ff47c889eb046e01447d2901f04c60f2c7dd4ed783ae1bac37184ad09562a2c76b864d1fde10544f58ff18ea61d147f68ffb1e2b13bc7014ed786f21b8c37a8ed6919f3b0c37186f5119e075c2e383791e2a105478d8a8b1fde193476bcab10faa1f1c76b4fef94c61bac25686f509562ad43f287d91c123fcc2778ffe9daf12b42558e071dae3ff278dca6306f21bac37186f50ca6196455a87e515621f543ec87c7203d3c567618975119e171c0eb8f150cb2059c5584f1593d61bac3718a8b0ea6020c3a28e02919f171c4938a7d1d8612b41fd8fd702ce2ac432c864d1516233c55a4ed789de3fc275bcdf91faa13bc7eb4ea586d20fa43ec9270924f1bac00c84592a9650fc90a8a3d222e4a5c5318a9f1d861bac00886f5003e25d406b80bd0b8e059c1f48ab10c9a2ad43f287d91d4a3adc11e89269dab12bc255878501a243fa761c29f15161cb47614ec98d6653d2761c1550b8e059c7618ab09d8f025c0f04ec3895612c42f4c6990bd13b069a092029d6354dc83f4ea186da102c1d24e9186ca126a01bc4ad200200dc27690169d1f235c3614e8b88be1df43fe4aa39562057c4cf49938b12264a54aca9502be263a4c9c99302be2a8a73dce0b04c63efa737c7a501b939ae6fa9556926f24dc4b38b75128d39a685e95589cc71624537495d820a473a416c95d14fa1a6453986391cc629cc14f8a670e5a261c9d3882c9cc7)))) (q (q (q (ReplayFast.packedGroup 6 0x102218ac0952651072685d8901115a216c41c8023095e12ac344844d03d254fcaac80b50ade3fd414f8a59006f153c01b81c8853f44345538a990d4209fe2c486c084e746b486484b6846b008c13f90dd046a008c13f90dd0d321a6c9d38f6d152a4b3c00c8011003e139c13985ad01ae041474391cf039202f42e8884c84ff008c22686890d6e12bc255869d0d6214bc80886bf0cc6197c48184e7227a20e40f480b50ade072452286c5131d07262558ff5089a4cf4987854f0aa6402c80d877d039109ce34c8683004611341398839115e240c2bc95590d7e135c350910d14b909ce011844d0d321a0c85481e9152a02d40618023089a1a6435b84ab0af2264c36190971d62243432f9099116e44343be955913ed08d6341823513162a0c32286a1089a1afc34c8903150a20e410f42358d6e22f414f4023846a008c11bc4750e05008e11a82370b5a1adc1398a67053e190429889b500460c5489e86b10cb9008e11a82370b5a299c2d38a6b0956290c0118a73268e12d43e390888047008c11a82370b5a09cc53786a10a6226d42e38a67053e193453b8235046e16b45338a6f09a2290c29889b50c82169c535853f0d4209cc01186e3095a12ac35e8ea51202241c52b90bb220e23145ba857b0afa289c3c380df06a2183496f892322a2277c13f850e8b8f299c320829f0d6e261c331910d0d7a4f8c52b4237846e11d438182348af3191431c8996846f08dc4da8531804608d45378273076220b431186a1070a037453587870a7e473c06f857f1036241c35e4237846a09cc11b8a6f00460e1489e845d14d629cc2988623062a19d440087610efa48944fe45318c72400a139c687070a29aa11bca43046a008c11b829f14ce016c39689df130e10a41ff864520e908de0118235148629bc37180110c460c5433a86b104e6016c4ef82371f3a085c2e589fc862b29bc3508023259e289c2e38b7484e7299c256942314ed08d601186eb0dc60064008801f0af209cc46e8103062a08d44e089a30a62230412b89ab066a039c7908f0f047a26c485b82371e0e455413280a10a5a3c92298c32b06b60d3c4d389ab09bf039c1e2c689123d08d6394801f0032040c37586e300220f141ad834f046a095c26f89e513aa20ec4e844df869e0d6c19584df01ca14c4094934b106a11b441c92f313dd14c6777826304e23e743d68f0889bf28cc50680e308da0ac489784df26962a4442f808311022a0c18685a104c63e721e2c01f0032040c46083c51466279419a90c2878b006400f810301ca0064460847524c63bc4298942d0789230623a87950c1a0e8419183cb087a49f2298c33b066a27ba1e2c8cf13a10c5646e8729003e006408182730af2008c53789df136a039418a8a270f2a0f1429893b913fa0cec77845318c46277c00c801106560d244fe853114d623040508a670106375a460c5a11df114c634380bf0a621af21e2c02313be0c5451380e5053e20b453388c106560d244fe83c5106e43743588a77120e18b435e8f3f0d0e168453543c5853e299c094812700ee02fc1e28a6a918320b43ca89df277227f486e833b0d623c8c3168a76862b039425684ab066a2dd4236885f21764d2c41b890100ee01fc0418127130e299c49383c5118214cc18a8a6b0f5a4f1c79349278c46196435e868514e5237624086b5003e209a467c9e513aa02ec07383311ca509ce2bc8019003e09cc1b0834b06ae29bc0828a2713fa20ec8e789b490772dd4412c85b104720e497942738af2008c00c801f257a29bc4128a670c8209cc4da81031076208a139ca67053e1adc1d88273117b1a64332427389021ad400f90c9275608043ca8272904b007c42c80230af24af441287510136230432c8a730d0a188c53786a10032007c4da81030b8e208a412c01f104a216635a8481104f509c9d54825804615e495e89870c8a29bc3508019003e26d408180e510463be485d85a1120229ac34386bc90472dd49c98a2714ae1e5496d47298d421a8c4e046f181ce523a2bcc02312aa11d4a3a801f0022552c06b896308b211d42bc91088bc31af446b86c48af324ec4b386f10dd61b8c25680190022007c1ad834f046a2504082894704ae0afc06184450bc208f44a7836d1296085c7ce8e8d1c9e1e942bc8e928bc33a6c7288e9d0af21e9475145d1a17624da2e3c8590d79125e23d86b5040246b41e1c3cd0149008e011954b14de16441c289548047161435b86e30022174423a8729152216342c88a8112c6178402d898f13c21a241e18a07046a008c52c8497148a181c2e389ba892f0fc410b83692955008e1b2898f0046004485b8175148a057410b8f5a878711d42c28a910b22258c1b2858d150217844c786a108ae4d1424b89bb10462914362884d21763e2c5ba8a59145a0acc1e1860c90471614548859112c64d144dd836508ea115c24b858d1502178435b8689131e102c2e38a588e53174423a85970b12259c381c3652211171e32285c68deb05740e145e186ca004400f809724c6543a2e8ce6314d5171eaa680508a6b42ec868452f8c8a18b44cd44df83ea4e5c0718a32862b12b425585330f4e23020eac79f01b905ce34687c721b1014626f89750b8e05cc4cf8051095e12ac0ea845114fa14bc1fc8315115e20e40f1933d016a15bc54f44df8a6a075453e817309bd) (ReplayFast.packedGroup 6 0x3f32137c2d1059e3e6202ec26f017602d402e827b134a299c2b8883f14ba1c2241fc46f092643c2384c25d085115c6195840f082627c44fd846708921214456852da1760e569cb8a0884f74be4a05825d021a1bb4107800f002e083404e897900fe385c3d687a3221e28246ff8e050ae637f202ec25d021a083c0078211002e08341d4914704f6017419f83350a5a27ec4f68479107e0c8404e87a1277901761078fab041a3e64107914704ba003c00b82631bee479c8ce80a1013a440c2b88f851f92139c0e88fc51f8601742fa8f5f0e120e52296c10d067e0cd44fd89ed08e24c1213dc20f041a3e6c7d6825f1f8109be12e810d041e003c00b8213041a0f846fa809d26860974086800f002e08341078df5014202d400e826f04ba04340078017041a083c6fa80a1003a098413d8fb50a5a3ec408981031ddd09be7cb826f1f3e14b47ce8103215d299e12e80b5021a083c0078017041a00748ca9557014214b4081950294bb297412e810d001e005c04e8e0a94bb083c106807700fe37d4aab840f14b9298e05d89ce94bb02ec4bc4a5986d252ca52bc76b14ae202c33a867d100210f43af4a578872110440086790ebd29464cb9138948b1f7c4ea42a387c6534a111c09304460a8a406c7951019290e3e991f28e671ccc8bd4a3d95ba162456d4a3780922d22519c9291c490c9619293d301f928b6009800901ad0b8e23986af1e0638c48bf84592582442424c82e30781289e0c383e90fb211ac865425b8c52096a510d32d03e50e961b6840f0749287634780bd29c119c62ab86710b9d285e232832f27cd2846233833727fa43423b6c9cd10990aee15d876c941b1a1c2cb9560940f060c31782dc85bf0cdc16f4a03a17a2dd24fec32f229927de31786be93e71d5c40449ef8d3e0e724f5c7df0fb61be24f2c62f269d248e22680bb28525412396c2b30e5a0d1c18f90ef12460bca4f0c63f080e558a4efc6ad08ea20222f3c5eb2646179a4edd0bb214d2756358880493a311743ff49cda1762dd24e4c6ad0d2a20243ab880a938b44745ba49c1889a101c1eac38f043d0bc6346816707a90b9e0c18e4480830b9c1788444802302ac020801093770cf49e792dc8eaf1cdc400875702f926d632b9274936310a47e0484182ba0fe49e781e2875b1d5c39c86f88417048c85581e88297052c1d6820b1082062a1cec6850d7d0bbe02182ef073a0c9a4d5d1d50fc9269e3ac80ad0a8d004600890c0834b00440d249a3802254a24cfc01118b9266e00890e2833b00440ce41918022064207ec01101f9179600885e4932f00449c6476f80221dba4c9c01126c9263e008937482e300440b8498b80224bfa26cc01109b1261e00892fc818f004406349758022458a424c01110911fae00887ea82fb00440be46f980221be2012c0110049259e1a8832292c701a48e34955807a38aa4a7cc95195a03bc5f3494b807e131a4a3c8b707c6518a1edc0112a220f6a4a0c7350522511a49dc053266924dea6488ae84330a6c10c448f8b22123a498c467089a1a240f4883920e25082496c3f9046907960af81e485af085c16b40cf8022032406741b59f0e37e40da8f60924f249c5b983fb16e1249e200840718d9248e00887172641241e00691a091c751945f948dd87ee0ce424648cf82aa42a2464c405118b0cfc24648c1867a487a45ec3fb003d20f645b883b889a5562416c8e311911fc688c89028e5b0acc1a383248e531ab440246eb88f6202a371d42b2739178635a84e48a9f11bc2a745d18c8a12da2e3c47324c515ee0c083d28af3102c91f456f88a6087a2a7c40b1079153673d8fa887830f042224531a472240a297ce851f460b4480c450f8c5a4baa26bd0010ae64072264c6450d7d09a695b867509c90146813902d04d23832008c0110992014225bce8f0d89027e04f905c895f0cec10b8e88895b02d40a144ab8a9e1534741440988ca122a1d8cfe92a6e401a1d0c453059e07a21c2c62d212d0c5687381f4853f03ec8e742738d12178211ad445217a4c520e4c689089a55820e3c21f02be071a02dc53f0bee477201bc79525bd008e159801988fe0e82008c23500460724344844d00220e1400c8675259e28b45488b7504e626ea00cc385003200dc40040199522117c00c403795221df400cca070d42008c86e83b10d6226ec54c846703ea2dd4316937b1022037c5168a5906721e5400c401f8fe2122200cd2df13c100462a48023089a004400f80370032102425680db04ad006601b805b0a92008c2268689039208d400c8315221a0a7c50b950d12050c562a48011003e008c11a81c9089a016c01b801901b655644fb825781863a1a00cc45d0efa200433a92cf04ae006201bc023089a1a2425588af107207a401b8ff484af4b3c8868aa7146e2dd486489c8803355643758019222e2884232848909161014195833713b60c544a7405b8046113434481c9046a17cc316953f1202240c48688e91072238445b90a903d24cf4987955902aa02d4256913d08ba016c3be8801286a1eec33a82572972253c404835d23d9095e375801904ae11ec1b6840f232e50641eb87d702fe429c98889c480b700444fb894114220db420785b3074a4f343e2805b0b9a12d450144ad881227cc1fd8489262a11944d3942713dd102622f8e8b0efa53649a34385870a)) (q (ReplayFast.packedGroup 6 0x486c38080df134a282423393150d524fda013c32b035227d44f68031127a083c00b820d003a11ec7df8027060a4074782810b025a46a48c191ac835309dc4bc84e3041e005c010801d0752108c1ec89ed09ea26940d481811f060c140858ede89eb117443843018d52288213bc4e313f6105420d89f512f627c419584e313f65564456836908c6083c1cd89ed06023efa12fc32b09c627ec1f083ef09ea27d44bc80310a5a24f2096c20f1f7e08347d4825f065604343cd87a12036402c16682771c1604b417b89cf25b20a844bc8fe509eb101c27189fa84ef1c14166825f005613d413b900110da01bc41584e71275009e1078fbf041a3ea4183830b1fa63c141ae8363026604bc09a8e0b1d0e402c1318053004e273c80b82d10f52406a26ac3e306d253421a6c77d2a650aa6350881284c3113423386a30392122c08993f6841311340b393fe813f138c04f810d001e0844109820d003a082410d80d504c20d3452e83d91cea0d2c154845d23690d36104834d07b30cac1cdc20f0422299a1a6c209041e0844533834d0ef60824271834b28760f6410682090436138c04f826114c600c426a820d0842542c41f434d821a003c00e820d0412086c06a877b0d36027c27182611cea0d2c88282a9841a0434007801d01aa39c4018834d08420aa21a6c9dd139e27644eb955d089a1a24231836911425042130c10d001e007406a820d14f201245268a19067a02ec73a8e710696085c4f3421b88be0d32104c209021a0f5a104c10d041a52dc130825d0a3a26a43028a5d0a921dec1048eed1dfe01741cd821a8c0b0434130851d296e0824726451d801e007406a945106ae1812130c10d0a3a0434a5b84e3013e003c00b826113520d9c52e93c320ba168405049a98422083422f877d05f5098608694b7041e08347398e4d1ce226a40718261147126a61068e71296e39341078e73135226845eb830b04ca39d474287a31d0109860718a2313a6119c344844d067e09848de81e8948311349ff44df8662137a51fc4512679135626a8a4107d628fa420c213041a46ea1ecc0bb017a27ec99f8a6887074454a174175889a210204fc4e324de29cc007802100622a0404f8a7d02ea0f642118e771ec202ec1c1409f8d2a10e4400810d001e005c00e92c9142616a43d58105013d2a0634a86f300421bdc00e929524ea1ab42a386510cae17043404a7d801e084400b801d08ba267a53bc79d0f560c8a539c10d0a3929be107820d1f723e8c132901494d7113434781e694cf11fca434a5d817602f45024a538656122a517c5b305e1228645688af114220e4163950494271ab4967427b8c9e1b4a137c27b1d0609bc73882cd1ce91fce31a87d90fe5096e0c3825a87ab11341ea49ff8d36522a4dec6390739260e35186890912538445688b5016a42ec47b81f50d82037c2c2814092ff18fcab14701841e084423e870092f7112422589f092bb02ec0f149118c760e72438c48121e120fe4fa883b0d1222d447b848f14110f661ec8a3f14a60fe44bf47098d464342271c47509c5159e2d085668e0f3f4c1668fa88e0303ec18f405180a2386413190408c0b1e142b8c45f2a6514b604a95108a3b003c00e80d5267e514226ac3e507ee294a208c45129250f661ec83e707c6260a1ecc97b07da29021a6c34906990f5e00b801d12b9082610489a901ca28ba1cac30b145d0e0e4f8815d12f10aa6107820d1ce239cc1308e76806300c4743810d001e007406a4031817600c2104c0e301ce26f2039c1831dbd017677682d11dfd0136a7f848c80630aa402e810d139e00c4206841113e227ec224847b009a01cc4d28467041222b4242832b26090826233852c80e711ec867404d855201744e78031082227ec23d840d13e21124086801d13da548c2328485115a42ec9cd89fb13da11941ca89a480630aa4086804d13da00c423c89a5296e038c7794031841e0aa47d6820d1f3601744e7821307520f641eb90f100622194895886f122246bc7eb807309ce1d449078fdc806300c410d91451fbe1c1c3fc8fe2809b08341548f9b041e3eb402e89cf04260ea417f847722fa0f6402688712256086c26a8fde809b46bc12182091fae1c9402680731fba14746fc42a980ba0f8405d89cf05520e0c23b84d5841e08441a594910f360c821c1c0bb07c2083c1098383134a4be423c934307b225e420389fb107e1bb410886f708aa26aa1c1c0bb13da04340f680e3296e0e0c4bc857112f2003c010846f21e211540ba89f102ba3b6a1c1c0bb13da038c08681ed296e0aa402e89cf07c202d41c1870909aa27ec23784e388b243c226ac20d1dda083c777810d2a463bc43d5879f0f523be40878f011dfa026c1ef870109aa3bda1c1c20f04260e0a154c3e1041e084c154838388f60f62154c0bb07c2083c1c1805d139e0834271809b0551138e05d83e1041e0e0c3848a130dda005c4ff84e30c0a3ebc2688a088c0b0f8405d8383041e084c9a189a50c0a0394504460587c2084c02e80bb139e0ea410783832686005c376870909c629748be817f13fe269450986a70fae07c442f885d103623b43028a0894bb2694086820d13da52dc0718eff1dee3bb498c91ae8e13084c9584383817601744e789790e1211bc200838313e120fe20089f08e1325e42b8c40713f509ee1378fa10596) (ReplayFast.packedGroup 6 0x3c3b74263801e264a109c00f131d05c60078170841f003c4c5420d801e13620bec00f130d031e00780c6826f003c47d4133801e2122096c00f0fd5036e007817c804f003c37c4025801e009200ec5670cfe444200bc0e31c99003e00b812d001e083400e8fd31f52009c16582cd1d0e406c3bd80da813b037c0fb405d8d221982010c6950b5e1b4200bc021002e04cc8e7809d00420d8c00b813306a2274c4f189a101de3c1200bc02106c60d4404e89d313c604341078017041a007402e87ab0f5204dc4f382630216268410980ef1dda375c77c8efd1dde1e2401580530b1a2452131c1d500b904de02e87ab0ec200841b18365013a27741a889d306ba273c4f18017003a0e5408589a1027e02d481b89cd10ed0176010835100ba1e1c1b18365013a27744e9846506ba273c158832b0426473c06f8311110222cc09b421380420d8c1a8809d13a6278c1ae89cf065609644d0405d80420d8c1b2809d13ba0d444e9846506ba273c22589e3021a0cac1078017041a007406e810b13421aa4077821313ce017412c8eed1dde375c0fa813b0f1200ac02988611df20ef42c69159048d084e01085af07ae1eba09bc09d00420d8c1b289dd06a2274c232835d139e112c529409d8042084c04e8133092211ba04ec02106ba0d4409b89ed1412084c04e85ad09e90276010835d026e0d444f68213013a005c010835d06a204dc4f68a09239e2694077820f04261bb4890852f04c604f4185452f9e323c4c3d5879f1a0d098e297820d0d9609c413187a91e1114be109820f041a379c6ec8ddb0f561ea43cf8574826f124409b43958f561abc132c6950da104de09b82130042473c09985650ae504de109802106a2005c106801d02161244372813d0de604dc78582651e961e8c2cf41378de600843728137027a1244109820d0aa2401c3d183950a5d1bce2488213041e3eda372c49100420d4400b801d0216084c1078fb70d97084c2b987a30f5a1b2c37282631bce0e5472346e5841e08348148f0b072a40ea2b9c20f041a15ca365c20f041a410c7ce82631c6d15d6132857489231ea4248457584c6390c71a83951bc9154610985508ae7383c2b9904d04c639022b9c27d04ca38522a8c20f041a545a27ac09d06171ea43cf830a87af00841b186ed0dca1bdc92d86950ea620043fd865508ba1f52185c20f041a29bc9ed857727b1017602e8e4c8427084c18587a309210c2e3b0802106ba083481f83d7027a04cc09b909b1e9e3b641688551141228142ba856b09ea4252109c02106ba0d441078213027a04cc09b86cb06163d0c765908b208d0c2e010813d02661b2c09b876106ba08341858e5f00ba15445048a050ae615ac27a8f3c861700841ae820f0aee0e541858a088d97083c1068f9d20563c341cac02106a20e522cfc20f2132428c7a6904f072b15dc1ca44ab895639e22a6c3f72a5514760619415261d13d6376896289330ec4255859e8923083c1068fa9202e09947df446f841e0834827903d04c639221ebc20f041a414481f82631c950c2e1688ea68427083c106854c84231a442d486550d9503563d28f42813f1a8c508409d841e08347d08fb71dfe099418590130f464062010c6f30dda1b9437b809f00420d2c1ab8943127a0f5c49a8ead0a3a25e404f820d1c9a0174061877b12bd0086108809f1272083406a89510042117c22e893d12920fdc87a4021a1e2084c43880d50422027c49c820f001e005c1068021013a39aa109c461013e03544a88939065649bc945893d080a4d7c4af40d58422027c49c820f001e083400e834f09ea1164aa58943127a035424c895f08de030c4a6823d07e63a62108c2110426210422c849108892106420926f14260d9a420c09f12a20f8404f897106561a24226848d115e22d441c88f703d202d44d4893d261e257c3bd89650d421b044de90e912d64fec4ac4021813e25c449a895108ce027c49c832b12f6027c4b5844d00422524420815527fd0086007802106f20fdc0b3817b1ec125ee04f821326ae25241fb8fe492f303bc4b24047a3d2011c2f649558292015c40740f180ae02a4078415386e6054a49dc34921dd24b6386870b0ff50e661cc91f89253003400481ae8e5b1b1446b89e480470d1c011424f88ee0acc18f824f08be1cb4a3580c68e5b117c23b82b3226a1cb248cc44d102123661fd801e90571ac441548a1889a22b445790bb1072429c0dc81e68cd7112433544df8b22137a2b3c6970acd22163268a4284b711ac12d486d889224b20f2c68d03c905ce0b38172907f13e4494482b8336469a27ac35b09e900c61ae8030901b11fc40642a588ba0a923cdc69b2a85179622085e48abf157c4d347118e2225523bac7752711146628c91c08e0b11a486642d5889e0b521bdc45306f51c0678190e0877b22d41de43ab885a0eaa335c3e32611181623f92ca8aff1124a33457187ea489a296c3f527d913d622f924289c71ad4a89440d88be246203dc6b100f60aec4f543d98d6227ac404439b88de44221a6c6b104ef116423a825f93e613920d4c4650cce19ac2bf888511b210bc9bf401f803e1afa096c45f069900c60689430804f009c19585710efa009e19584e313f6009c4e783330061009e12f80271fc900c61cd89ec804f097c19584e313f608440d489f5081a00c44bd893d004e))) (q (q (ReplayFast.packedGroup 6 0x1ac4010846f06022abc34c941b261613d43ac868088df0084358844d08a629ec50d84e523e21e3427a430188ba08b430b86110fbe0c0427a817d08de1ff2180c22d02fe00843f18a610d621e342728a7b1186118c18089cb032a0f544ce430188c60084180446f8946129438a870b20f641dc3f79078845b00843f18a610fbe19ac557822d0f1a13d41d38a4f08ba05f43bb87fc874f1a3422883690f8e0fa40b392770ba908b6010866b155e1a343f18a610d62139453d844d1186118c23786790d362a7441d94e126b622bc05a8a1b107251940f38a4f02aa08b415b87730ebd08b622f87df09ea05f43c1822d074d11be01086b109ca29ec461866b155e1f8c53087df14ae13d42318021107622bc41c9465149e11bc3c08783110b286c9ad8a9c8f371e3452b466b80421f8c53086b10de629ec23188c30d3216dc3ef91ab139619ac26c845f260e286c09984f526b61fec3c08a9c8cd7008435887d70fc629843798a7b118625c44b9844d262a22b485d84630d322aa43548b751f1607d451d899d01be11fc442927b149e286c335935b04762a74194807b087a1e6a4b8c44d262a22b485d802127262aa24b5c4652931175625184a902ce17524b2c15d0802436a4b1c093254a023c01249618b4644924afc6830699256e379894492b31124aac49438c8a250a4a9c9770c5e271a4a8c6a1137d253631c89c2929318e453849458c5a251247ac69f11e9251631c8aac928718e44ca493f894612a434285ce927b1624552424d86c60932180c3011551230e01083e107de0fec2038a61149e230c4ce49398f22291249ac78521dd24ce3508a6c90e721cc8d549158fc6203247dc4a9094e1a8c8ee48f58d422a92476ca93155a29c4475c6b104bd2356350857c90e746b43088617212121c634f87ea90c303dc079802490831a94554482d8bbe41f23f5c4a90f53129c8ee43ab87560ee2379c69904ed1bb635a825e8c4f0f8491f45d38f2a528a2d5c04912e5138e01089cb0b1226fa266c23d077501f60b084e2804304b40108a6d004201f44d992c90b0a16aa03ec021259216142e986ed14ea01f45328627094a129c8d591cf02fe037c2668a6c8ba700840968a6d004204b453886910ba64a144a945d3804204b453886f31366174c4da89848de7008403e812d14ca163c3768a750d4a12a425284a72356473c0bf80df0afa235447686310bf9174e3768021025a29d4353807d14ca18cc37988f310c64d2423685d28e5712a4252872a8ddb04b437647018aae20b42e746ed8dda161435582648ddb008453680210dda26cc93a91ab0c2246b2376c0210b5716ac2e9ca13144916ae23685aa8b2b12a425284a701ca1aa437644e38f8e174a010d29500424b1c4b0870100fa284c5158337151e12942ca858f1372138c06e8fc50f4a3fda3c4c83b1301138e8e7806f09c51c0603e8021252a29fa2cac58f0b291b3e26e92490e01165623385948c37186c39e919a8c9f1a54367459581ca1e22010d26f0d5a4b3c010864f0b2a251450b893e8c9f1a3c03e895b0c9e42cc514472b8cfe48122cac5950e551c063c88728851b46ac38093a50519193e03e926f140116ae077878883630fb41ea407d836246ac8d6807d094a40020d8c6ad0fd616ac3d481b10422270c32789c70c521bfc4bb865b0da5193e3f5864f24b51fae2d487eb0da5069e0d387e323491fae3d486230c9e195432d8841036212a43f5899512ee1204248845d12fa21263e382f08fd71ea422681b10952129437f89c3155a1a54356848109222024206845d0fae283c52480bb02ba078c42688e90fd617ea37fc4a309521bfa420c4a3095225b449986ff8d1a057c37f93ac8fd71a9455047a98b521b4c09684a30952188c32786550cb629d453889850d1a057c2e788e71096215c296821f14aa111c3ab472b8946129ca17868f0e551e2625284a70d52447c0fa400f868e003a3b7d30f14291d9625484a70ce6218c0f946f98d4e511431a885d11da1bca0d8c1b11c5d1bde3f1861e8a87150c0b846eda43223d20d8c6230c9e195432d86f71332265412d89810d4e12a425281b10bf623ac34686ec83631f5c0d846f78c46128c254876511c21be434686f68df3193c32a876511c21be431186a70de623cc4319445025a29c237ccaad0d1a1be23b2c6550c9e188c47587650cce1bcc3468aac8ecb195432787650d521a9c552476591d6188c3798aad0df2239c42b812d275a29d23abc47b09211be631184a309521bde0af85ce8de712a425281830bf91bb6254869511c2128c2e687c50f8e27444be45d78d66497a2e9c5d30cd2175a217c357044a1d3c15641a981ce11942c886a10352204c247842f251e2402372c8d7147d1b2e234823d066a0c3233fc4a709522292310c4772391167e224815d0aeb0e3c0f144ab87de0fd41f48b9a89331264255425f88ea116434d825e8ae728dc6a5456588fe0d1c87b4551827200e48b4424f8c4221cc3b2400f801e093a12fc00f04bd09de0078276869b003c1a643d9801e0f6203dc00f00f5004600780108a5f003c52843ad801e0eb227ac00f13d5136600787568923003c4e440cf801e033a122c00f0489069600781a488df003c4d143d7801e453a1dec00f13350676007819c8323003c0c840fd801e03f21cac00f132d0c2e00793ba8597) (ReplayFast.packedGroup 6 0x40108689116a23dc4df86a104fe1b044dc858d136e08344a640858002052c04289c6829700843448870810b00040108689010a254435f40858002000c4d9890d116e20ec88689ae800700040018475010a052c0dc86b10de6270c1d392b5135906e60a58001010a008434484a9094e271c34f91dc829700040428021129a18b434c834d138d021600180210d6a4d844ad8003235648fc0e790108007008434484a9094e000c04286f30d3a4772042c0030042052c35080851321052e001811380421a243f5408580421a8404286c312062384550822d0041021634e825f0002021427189b8810b1a7412f80210d421a7c2528a8f10e624f2001c0850d32000401086f3069a1ad44a940018002008434488fa8003044c00085b70d32188c35880052616000c3ff87cb029627545228300829713641d6861880071ac400140058d6216dc34c87fb10021f3c001c43907b24c1c405400180421a2447d84a52002128c7fa80210d461a2433f89030d82161425384a90ce6218c31181ed0296144c001800108561134228876503ea00140bf80df1c16045c042855f03be051491e841906b2253a042c9430041000601086890d46129c254867310ae07a405a81e70296144c273867f12061b042c28863022617cc00080210d461a2433f89030d824e842af4001821a0002002c9490041000e0a5851309ce008435186890cfe240c3608585094e12a4339885710c6044c2f9845325ba54140f380b50abe000609f80210d460014001800101be07d40f88e0b08d606e442180848297008434486a3094e12a43398857116e218c45381130be61b6c0018595054a114c98781e70b9a54142338489214e54740e082c5086e0df40a545cd8be600842e6863711d9173653288eb14fd165622f933f098a542438c87fc854b008450786371401044e01086890226251447d411380421a2408988fb04070084322862d1331044e01086a30d1216542e68a75089a119c152848929c21fac45688af116a02d43118641217620e447b8a8703ea079c36081550b0a044c892896f0406025c1ae8982854b0fbc1fd8a5f054a292a2e6c0210d1217322cac0210d1216542e6c62d11f5165601086a30d1212a42538aa50b2a25bc91e8673146a218c5ba459580421a242c885948b570e548cb458388e61c0a2afc0210c7225b2237c3650e9a1eda1d2d2ef128509de34c81330ff508b60af893e84071dbc54b41f3804218ec37f40218042080c557822d156618a401081f314f611d41018aaf0d1a08b455984a309520e9c527804912e64ad44ce815f0b9e237c47388e910ae160c2b78a6114360d6485b41f38042080c557868d045a2acc25184a9089a09dc4e584670c521be412d899d14c211ec1d38a4f08ba0db420781f3109a237c0f385cd02aa1f141d241f38d4e12a425290bb11d207cc90e85fa874f12a442442778042080c557822d156618a437f899d089a1a3425184a915521a94237884d11be51940f385cd149e05543e2845d074a29843ec872a840709dc01086990f8a00b453d83a70abe272c2ea8a610d6a1204010822d156612a425291ab040643240bf899d0c6a16ac47988410bf916ae2268021116e212c24481c308ca057451d8a4f01f616aa2eac0210d3209dc3e2802d14f6118c2af89cb09021ad422683a7045a2acc24488af1072175431186311512184454e8a6b285e05544b985eb0bda16ec25f88610405184613b87c513fd1756010822d15661a6413b87c5005a29ec23183a7089a157c4e58489115a11bc55445838fb212a42528635030a18022afc0210d3209dc3e2802d14f6119c1d385cb13fe221221dc6990ffe1fec21d87810ee20e54297916704c509de0108699045a2acc25484a515521a942af8a7b08b209dc35a913d1396293c2c18a61242a26740c1863502ba10042fe939f0385160e25484a50fb2061c8808a268abf008434c822d15660e9c2c18a610fb244f42e58a4f14360da493889cb0d6a509c8d680dd14761bbc39b9373065e04cc1eb89ff0ff6157c54e879f01863aba2c1c021074e08b45598aa90d3244f452785d5133a185c3188a89004208b455986a5094a129c30890bb220e19ac4e5819301ba07fc3c380df0b0519ae010846716ea4e5c51d89730c1a1e541a885ad0fc21f7410787b28c2f0084554822d15661a9425484a50c2e42ec474846f0bf6272c3eb8b750c1a28ea30bc02115520e9c89e8a4f0baa267434c8611915a213422680212816272c23384850b96286c197930f26aa0ce451d8a9d12e627a4967879525be03e4952877b019e169c2b645d5889a00841168ab30df218d40ae89cb0d6a11bc426888b115a29ac1c58a9d08624b3c99f848514760cbc50d446f8d4a12a425284a7220e23a42fe817f03fe17ec06f87d72722160a1d3c02107f60fbc2038a4f14c20a944ce430b889a061c3538a20845b08b435880211012275421c847508fe29ec51d83a70f1a0c2a1d3c0210ffe1a6c54e87fd00421d8428e8e8b14350c2e010830b155e08b4358880908ea29ec8868a6113aa1f141518a4f0f2205f2185c22d0d62202421c89d5094612942db86990ffe200434087cf0f960eb441688ba8603202c21c830b0d021d64400422d80421f8c53087d7045a05fc1808a4f0d620e9c55786f314f6090444d88b110750c0611686110c26)) (q (ReplayFast.packedGroup 6 0x3ea497381fa803b4fec2b3801d26d6150a0d4c205013e12f4001928b284e037422381cf0f0e06a42528465077112962458823115d06a665081a919c1128e5e581f2855318e46724205a67e027a069d0ed04361c6c22f877b1276010c15980d308fa47e4a5e93510f7a098c3ba8026813f12f400185cd08be1df42e280030d12027c19b8d1f094a349204fc003013e0814154840d0d32128a154c6891a3e36cc22682a88947144c31c84a30d850c9641c942e813f0c942cb8c3f1a3e113404f4325864a0cdc68f8c07017a24c22e6c0d907563a1a2e2c21b06920acc49d804322d20062180c3010005157e3be845f0d6a12048e7900b01ba4eaca0687a5293512f6001855f1b1e4cfc25e437f90f2112423282b106fe53222b4d3f91899157e001855f1b2912f625e8cc88abf1a242478901120620e446386a10d1202f451f9141260222e429f8d410ec222a4a0d85c51b310c9619281c927ae30fa289c96b1a51062e0c58007a33e001a130c26117e905463df81510b81138e48688b7297513668c68f60895324342248946839f073c25444d787de2872261c36907d20ed225ed2e71b2912a665083371991129e22881e884c3098449844a5891e128e46b942e893311345084437945a4592216c74f0696258c98641f98d4607e21ead2a70d010f3e3ca847f06920acc03687ba8603041c1808f0487734b9c69243018602301c0738c448763209486843ab817a02ec66d422d875607bc3eb885f21761ca444088ad0f0e08b21d5c46707da06040f7885f10ba42ec440889b115a0eaa1d6c3a510c90e9e1ca91ac800300044aa40f1800203c2003c001000d0e96000880e864b119c2328c06863342ec5ba8bc6846312641d840d388fa1dfc22d82b306921de43dd93b501a608c2180c0e301ca3492171c2b3069211f435a880d0f2a4ebc22290f70f820f3c3f242a988ca0aa2152c46914b1095e3a887b48463098c07f8324845b48041884227866e1194158937126a906be07f88ab035d08263508bc6840b16442cb8db284074ed44d541fb991a085c6ab41f98d42311208fc93104c2044408f94ec839f0cf457541b981c611b403f83352695021624084590bc24d8c18d91b7235901c6959825300e244c2010c85b10ba205c44d94cc8007008457080850cce06e459f81cf00062b240fc846514262c520fcc411164a44f44e08b58837302140108ae1029606e20f9c65f2021073e04281b996ba1a845aa408580422b840428b5d02962cfc0018ac90902124422e8b2507f21a542068b030d5e2024405873714261e3458a8465142e0f545a78b590ef609da0a5c6af08e6116417186e30c9d0416203801e810b00845708085081a1a645ac80dd235a1cdc99f8b4f0d123a2c3c68b5502fa09fc59280afa92a240a042c02115c22c0c0578b3f020a2d3c50b8084820b008457080af167e2c0c976845d164a03748d68737284e1dec3c68b1504ee1194197820916b102be0108ae10dda02bc5814021804249bc010933f169e1a3c5ae8105162a2d5401082b308fe07b43ca83490c1a49ac9dc90f701be1cfc887814b167e135ca76414b8f2a11fc1a490f72772183422b86d506324f72089c3ef003d04160828b54804300840898b3f1606114c0f6814b087210f45aa8193162a284c3ca8b5d0d1240740e781b9203648943bd8b4e839f119c90f9561115a15dc9f041b986560b3c0368e868327119c197952d16e9052e581928b015d044e581812d16ba1a8c344812d16ba552c5a78b55261e235c13f410583da0bfc07780cf820e3c12023c2312446011a057cb4f01b2095a010c6a916a9000e0968b3f239e00848d586b52192000c59940218d121a345ae89b516b1000e0018021010b509c58a4021800607ec03581f905fe0414a0680af107622b41f7889710fe1c14195832f1606117c8854003832607e407d800307de20ec456887f112e349406e91ad0e0a1cdc197860f1d163382001c3ef03f607e4001927528563f92001c1f900d6063443080f302fe03ec0108003107622bc41c83ef115a225c43f819306de34b40428dc328ca3574382832b0666089c649408587de07e434c8705065e172c674402188c60fbc480890d112e22dcaac842d283e0ee2001c6a101221afc13f89bd0d82188c3208585000636ac6db84bd25e9000e04881710006368c25f92f480071a5c06784c30ad1000625384a50042000404286230c5a1904001894504062a1c552811301be052c468896f0b0a162407b809725ea12ec54b4113a39e0002001c0850c46000408981a70042191424080030d12129425381b90d42073c46886c101be243410288b70f1226120e7c02103720004240858925de044c04280210c8219144c6820d131106e601080850c8a000424092ef1321052e01084a5094e052a089c021010a000424083a4810b06e40428021039e07cc350811283e7000454794271d1628c450b8a0a839f02144ff41b980060084499811282971644468408580421a2425487a9000600843508a6d00421a8434f8001090202140dc80210d4207cc0e7814a83e700843448463154226443e98411148d073e52d92f9000106e601086a103e626440a584a10001052e47a8020810b4bbc552400180020084042814b0c5a271a0a5c0850002000c4d9802102962534322883b12ee20ac4d7414b810a) (q (ReplayFast.packedGroup 6 0x12fe25f8619185512fe07280e717f90d0e2c294ec85f71ac496740c5818a0836745879b127205f20cfc73d0e6214e208fc66d1379032e259856a818b03140658689023e2c6c59d8451099e2cf42db864b041a240448190bb220e20e4463951b03d2055405a93f5167214fc2c4845f0d3217ac98184b3097e15543b0819f15ae1d6415990ef05f60d0c8fc419f8d32117c0cf420d8d4209fc1068b38899f1a8429e9464823f1ea408f41a98d4214fc2c4857c823f032c08f81a9099e240c4868839116e51948868762899f1a84344827f0d7e4cfc33f41a981962c8c08f86a1137a243445b883b221a2c6208fcb531642519441c88af106206a4a3840cb818a047c06584cf0ba2157c344848f1202240c85d8839147e546c362815527ea30a45d69393105635822afcc2b0d461a242eb88391206157c36045d7947e546c6c5815527e917462a084ce8abf08342b0453d9072240c4de44cf8196047c2678689091e240c41c933f0ee5133e6c9868528ca20e448185fd0d7e1f1c33682f08197047c0628d3d0b221a8434486c1120242ec883855f0c96117c34c84cf181a03949c981f11a5e05fc06544cf8b6e34f435986810a7a067e32585b7239e067c06f84ce8abf047c69f811f1a7a164422f86890d421b0448089031072231c0d3928b1a75133e46a84cf1d91032e35880ca834f1a2435080bd0a7e45043c788b8823f157c2c885970d12069c08f933f1875069e2af81a70f52165c2c883fb0ba220e44579471086211941da8d2301a636c22e8d465267e36c2204c3370811069e2af85910b2e069a2afc0c50abe1a2408f87830bce17442478903121a20e445b942f21521b144ac815527ea2d9c4158c1e8ba31a2408f83fb0ba22da44158c2108c620ec50e88af0bae30ea2f3c689023e179c2478903121a20e445b90a928ca1b144ac815516d6308c1fd8653118a242420a861c8bcf179c62147838d12047c2268c13091e240c4868839116e50bc854883b1822055460593f5182a087c5b1865312120f8420a88c517a91d9e131807a8e5718e400f40cb8fc650e4065861e8bcf519431c8e8e8baf20e446793f4834f4cfc6a6419fa39e1acc2db86810162069c24091ab2756067c2f392070e55157ea13855e8b031f8c1ee45418d3210321d2c787291d06561fb88c481971e1c2678580818b1e0c34480c5166e2c6c59d858d0d421b04481883928ca1ea459e40c58f061a2416080cb0c3606543ae870308ce51c423388ad115e22d485d883911ee429c0fa908d21521afc02b80a902c6055c06282458c822d120cac7830196186c359819512b209142c68b2b287251c43ca846516190916597947108ca50e43ca8b10832b186c2c28689115e20e484690a90d8a02d40aa83a50b1216345a18ac10ece1dfc2b59133032a19342eb91a52a7a150412243a5968a164c99f8b4a818b16242c680c512ae0e94417470395b2163456e461b963a163459040cb8f061a2406586a308ce1b0448688b728e21a2435186c1121a22dca7680df08ce07b458e8b210c8220ec22681c901de007c381832b160e1014159921b15d1032e3c18689089a1ef4065875d15b21b041fd85d10c82240c486801f156e20e445b846328ca1c0c4158ade81971ef43c180cb101a16dc30d480d98a61b0c481890d107222dca3292f90ec5032e3d480ca8f7b1e0c58e8ad30c821b0c48688b710764be458c47838f061ef42c885991b061fac61a47ef8d6224523dec6b70f791fae344811e8f7f30b4a328c0c8f7b4cfc2d8900a8f7713b4800461d97be557c645461981c6342a0ccc61d0c320664869461b8c9a186c8e747a98d32172a3c4c44127551e0e25086d48ef33614a328d388c370654359861b2331032e35b866501951dd621184ab1fc91dce51f951b02ce36323b7c59718651d9e5a3946516391d96a328b1a8ec72cf441d8b308c87190c3b184ed1e291d8e7fd85071bf9190e7f38fed09f637ea065c1790c861d8c7b240b38166032c0124763a6722b1c0ae8b228ebb1a8c3508adc8eb32c2c5ba8b3a8e570acc8da470396522c6456a86ff88ce51c236dc6a329d5151e3ae80b10a8d1b5688686f909571b6c25586d48db712ac36d46f9a21a1bbe2118fe48ddb08841ab90b48dc71a8c61d46db880e0fec5cc46d59746100469746978c8a2b0a33fc639169919e65a6858916a519ce5628ac28cd718e456f40b381660092260c4c12aa902ce4ba80b28c2f16642c885971b3d184648688b728e117f631c8d928bf71df449d45d5889222f436045c586e652f22b4c597177d15862c885971b15150e31c8c2c8a27162459d44bda4aa027a1a9c353217112961b5913504c60c821dcc3950c190c0638480e322b50b7e5e59377179d027e04f9295013e000c93785cc84c349bc34a80290f564624400420587f205743b341fb87f64d4c1da8839086215820e7c407279e4eb20d4c43107690136072804c813f027c6ce8003035237040e78c4d08ce4e5c85d88ad0092357499f947b19d1073e6e081cf284e34b20e7c0e7267e33a40248d5d01ba1e1c1fd82268353027c6ce80031b7637042c580bd285e213442990bb106e0b7c69694270ad1027e25e809f040a06a43bd8003251627fc21c843d08ba1d8c180860d0f2a1ee40e7832b067a0cfc19087b118ae0a3c14883da839f09847e9834b2446) (ReplayFast.packedGroup 6 0x3ec04f8b290c5e553456b84810d6a46ac78193a5035e4eaa07dc0fb03cb3a2c3cd91ad01ba1cdc0be40fb81aa03ec07fc34708fe03fc159845b003249ac07a80c7263e267a07dc1ad0d0e03ec0f281851f2509ce2c4853c8173008c06a92550171079667d88bd183503ee34388d10af502e625b86870d3e18bc35f8903107202e4482881911aa3a2a05cc6c51a5d008e011879b23e216ac2e5402381721a1c06a81e5096e1a7c31786bf120620e42a586870c5e1a7c35f89031072240485d802301be03ec930882283cb02e41598457068a1e5493e83c72a9102e605c82730c4e1a1c38586870d3e18bc35f89031072100448088e103ca150469f470b8d3e18bc35f890310721b14385427381aa1c8c139470b981a22f467640b981aa1c2c05c87228a97491458d40b981721c2a0f2c5b303ca057c2a540b98d0e1a7c31786bf120a206422f877d0ffa02e48d6472380064d1425bcd410c8a234425b470b8d0e09cc44287230d3e18bc35f89050212240c41c870b248a2b4a385c8bd0e16239a442c69f0c5e1afc4828109120620e441188bd11ce057467647238c5e115c343869f0d7e241440c859d0efa3a2c8cb864b0f722212139c27303f21322139c901120642ec41c82730d8a305a139c68704e6162439142738d461a1c322827316ea1c8a442c7d711091c8e9228d568b9f1cdc101452b88ca0412294c435070d147e89e81f28a2b4c3c57c4063a022402c331865f0a2a147c295852909ce170c8008ff51c16405c391807f2012018a1f8c18507e1152e2a585ce91eb4c3c65048ed800612f42e648e78c5e52222bdcc2f0af6359a139c27319ed23563e2816a91a316246ca48bd88da281a371c6a10dc515861fc88bc837b113434486a308ce06f435f801f0ac20b72467d2451a7522f61f68d3291771a8408248a18d1255321f8c07f07e20712439d245182114c629886c290e31a64985800490ab10f4400416187ea113c1b4816128ed1c669228af489531e1c100427f895209fa38ac7150e32553a416c44b141920961a58793276d1ef60bc8e608e9b030c56741c18b5a1e4c45041bd889a07044389315109a06f44ed41c1a152113443881c126291af648688b7120620e448090bb0d0e203441690a68d6710a47f2892707fa463a2ebd245261e2f9a264c6870991035617d80d4894b0acc2eb84a48d2f16143db46778d421af2237c85525b90356237874d018a035464d8b0f25ce346a06ac67712be1d34062846f01aa2efc56184df1701035633b846f0e9a1a5c06a86450d66031443986a10d7e240c41c87bd09be17849ac879106e232aa3dec7bd0de615bc5a640d5818a041c61d8adb17de039c19885910d62139406a8f288d2f1d34237846d117620942c880ef0d2e4c5a3a6c46f0cee1d345c78d1b0d421ac4272879106e24d64678474d8cee257c2c1867708de22f435083650d6213943c882f30e9a2d9c1b888c5a6b230423a6c7770e9922f64af88bc9187491467848738d6611cc5df864510e522f64128c3a8e9b11b407788bb262e16142c687b70e9a2eda412cbbf0c8a553441248bb8d4611b436d86c101de24045df90bb1f162092439c87310110e9607383a491731a84455c8d704fd22a69878c96914f3f247d98307201d0b2e3228641171908be06382cb05f20bdc15b8975045e009a450c7490f69222e20086f48e5f02f4992449b8d4209fa237c6770d6e1ac4379846f0cca404432286410c722ee2237c6b10cee11d440487db09ca1cdc379910d093616142c4859706e20bcc107846f0e5d126e33b86b109ca11d422c900b0f4a126a442c35905960294a00954e90e753c480847f18c722e4a2b0c1b70fe1144e2b08512861711ac185459f87f2167a438c689114109fe343827e85570d8415546f78b121bda430c45112c9189631289ee80fb18fc03e45fb88be17ea25ec0c509791c16240870486130f8c18447f388ce28820b5c3f50fe500ce019816a8daf117c36b485788ca119c60047bd818a2bf21b8c79b06e118ee31d954c8cef1ef43cd86d50f220dc622e882f02fa19dc3fe8777041e13d41b8484b91ae2442082c6450209210e23285778d12113400f430f861e15dc1864841a61e3312417c45d02fa1ffa416c44d215206dc98a4825a21a35c23dec79b13aa29143ed84f5041e1ef2411d2451819203e35086a3185514f6236853c901b4c3c9228ca68fa31194197921e8f7b1e0c36a47bb817e0cc41c9478f89be331a3c1c45d0fa21ff22a2c44b13f9144e2898b38850715141414773823637e238fc2290e3e00fc15342ab81361d4415547638b621eda062d25501891cbe5a98b2f09862c8238bc1791ed909f613e90308e1705745834313a8ca2b4a140d12d06260bd213ac28104ea40e2179c78d05e5095612a926d0e6a1ec237bc6a124b119fe3a7802685e711d41ec4297852e45b4179464b90021ff434c92f685571074155461d81ce2f7230cc19b0ded17a62db85e88bfb1c2ca3442018d6250e20d0c06500d2497a0a9c1a102a506ee153872f222d06960dd8dec82df4ec423986b3040206940588608807b0acc0b780a1007a512a136ca2d04d9179e07180e716d1175e17c871705e517463cd84f5004e1e444ea457d86ae525a2afc53f01de12e22aac7bb202d14f607786da8a7312fc78240b3820e02ca267c0ef1675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6341118024845f1da487e9230801f11fc1a382b308be003c07c8271226a08bc12887990ac91da60b387c709a91ce632685b710e11c8e1f7935a8e1716cc6cd47058186332a185c3ef06151bf698a848908ca3022371c39523b116ce2d9862910911b662028c7282df45fc355943f0d2a05ba2f3c5e7172203945b0468b828e538c055810a8c5f4534456887f112e1c12248c45d092107fe39887b080db07fc096806c82df05bc327462786ca0e6a1f5c33f07d507fe036926f03fd181e232833307d517fe19288ae88df22b445790bb10722dd4a328bc487d70fac24241ff80da284c0ff4261841e20020ffc06d08de07fc5c78bad17020cbc56180d9017609820ffc1ff16fe2e2c55f80bf066217fa0ffc1ff16f22aeca6080bf0bff036413045c587f64d7a0ffc5c515720cdc0ff45c5865e07fe06c81ff04c339d413092c88b6b23c4441451fa8ca0fdc8de446fa58e01b6036925500da50fc03685b516de11bc5d080490c0e2b2a237cb85172e0ac42da8b6f00da160c56583310a3e2ea41b484691786113c347846e8a3f01b422c844f17860e045bb82170a3d16d65c2806d178616d45d08049046e2b2a2dac44f172e11b411b8acb278a2f2228fc0c30ed24c3a222c46507c60da449b8544841b1a3c061837b26bd01b62da94270b6a2f0c1068bb516de147c5b7879508ee1114159834900da17ea222c467159601245d083fb170a4d5445690bb088916d65e1820d159601245d08bb508922e5c23283fb066e12144578839147d11169cb8bc8841b0834a13820d16de111428fcba903130bec0c48bce888b152c106c445170a0afc1064445972e285c5da420d972e2dbc2228b8516de2ed428f85cb1d162ea434c87c5179a0a8c12d8ba1041a2f3a28fcb6f221a172c5e48bcf0d321aa45ba8bcd10c616cc3454445972e2f24215c76d261d0626752825b174244f45e64007800e06221f8c34721dd0eee1f1830a86a71a3c84642a5842a5292146c45f1006506ca294271856611dc2e2421faa622eec51940758e7201d419141ff817a030c55c41f384b636320e2c1ad0b5506be35a8481051905ae0ff91ac82b70f9c031c445248901560d780d50856120435a805523564e94413405580c607cc086834506f20152043c669104101560c2862f0d3e27944808905112e23a408488190fb20fd40b592870a5a180c3fa85ff077607140ad805504e21bf427d85b5010e1f24490882880c707cc0318345035e008c6b0844d13ca240c41c821f227a35ca0f9c063035e008c06a86d880c70d1489e802301aa1a2421581f3235a1f5c03182a50d3e18bc28f818512022414474810921ae2d3497583f119b20d4c64242a581aa10ac0f986b5000612f415240638046035421581f3035e35d4596869f0c5e4bac0318cb888570d1489e8689035e008c06a86b7035a10ac313862f0e16197c7ca46278c4e30fa215c6891aea35cc60f851f02be281c481842b28bd1b666ba8d8f0c8a0fd423186e30aed0d161a286d88e33118c2bb46d9835e035401186d90d3e18bc4629359114234ca385c1850306307a379c79b105e1b1636e86c4835f06bc379879b01ba46b43c886f58fba0e5410787828de706bc1a2c6b5004603541a286890de61a7c28f89031072233c922844d020a1194a138cf08de735449ac86e38d4236ca1a2c02301aa1adc37986450cbe05e47bf815d02be353a0d7c1af0af2008c06a86b7068a1b8a362c7910a5d06be01180d50d1206bc371851f1202240c85d8839248a1b12371cd8f037a30fa36ccc3f0d461b620d7c689004603540d786e3118a1b6428f88bd120620e446146d9a6b23542362cd3b288a21ca0a6c46b0fb2053235ec5911b611ace59680bb197118ee15c80248c4f18ec6db45ef87f2112424245e190fe461a2ebc3f90de907ce9a281f2888b057490942bf81ba1e443c691ad06ba1df474581e504ee1ee43ea870d0e361edc17b8131239d07fe3f280dd0f1a509c8d684810f721f047458445057e4e640ff41c186a207022d5c4ab08463e1a2bdc365216d152e3cd8795259e0d441dc86750eee24b43d84541865a1b62295c32d1f9d06be22c92cf0cea06ba28fc69f13ed06be3cd83b90eee2002011c0230a8203540d7869f13ca240c41c852b275a1a1c922930f0c5e147ca138c95227a327a295c44d0a55147e41c81bd0d0e1adc28f85d6835f06f40d7854b0af64c3c41c89030936509c692457b8a96509c650454b889a1a1c2328a17117633820d7c1af188a07e4455452b8d0e14aa2a0c0d50b961a6412b43cf81fe0f3a0ffd3a503fd0eae35a848128110a9608680d50d6e0eac37980d91796197c76940fb830a0a92031c6b50de612f431780d501f5008e35b8023021a14f4317859701aa018a29ec0d511d91326215933c896f12cc2f743c7a6f632d21e0c6b70a3d0d7e9878b00868b18bc28f40b988aa06b4483836d081602e489d4023804644f406a82578d6e128a0d7d30f17e9008e011868701aa06bc001869f0c5e1afc4818839261e1c620d7c0230d0e03540d78257096e1a7c31786bf120620e4406425781aa07ce35a84811e0646ac8e784590bc248fc18d83c0835f008c06a82370d6e1a1c0d7862f0e1640443ca83510cc61acc2d68256835f30bc35186bd099103ee35b81f281730d7c9404023804602e492a868701aa) (ReplayFast.packedGroup 6 0x676313819c84531e6c362837a833b067421493c10f364434362837b02f2197c7b08fdb29b60b7c314815d179906762a5819c838715ac8c2826e813316142c3814501323622043c15d0386021c031419d86c61e6c88686c506f60674a41846f0452312c60c85b3189908a61148b9719f221b4696446f9a861c2c6ce4229845211bc1978cb310da33a2237c1790bae05747af4229970a2e842378544833b0d8c8e791ab235a03cc1ca819d0e9e08a48c145e198e60da463b417382e60d1c46f84310bc10e1e04291ce8333057431a852d0fb21a940ad8087810e211203dc64d0b6e0e1c358807b0ece1f6c3e581988d3b1f1c0b3946521fa4aaa34bc56f261e36e22ebc65f29b63f22260d1a30b5509062259463115a22bc4588897111a042412042c788c6112c163443b898210ec3b887810f96098c297424190c209043f385d683471f4c0d145619aa615846bb82c782ba17bc1b482c68c87085c5f1462ba77e34846a985611aee15141b4815d058f0b1c457413f812e168c09f434782e622541a344c18f2e10ec13b87cf0f3214ba1bfc83906fe078a0ccc1a303310e1e3e784c0831705640c542d59ab251946df42d197522e5c2228ba0858f223441c81e3070e0e2c16882c705a9181e35386a91b8117461fd86d88b8b1dc43c08394854f112c0ae82a68acb18acab14557a69235fca038dc088231a3c20844b7857e147c60c43b78262080c25b83b71a0a33e4a8c8d2b04b60dc469643b786ba07fe22f877d0f36172c74586750d320edc0be879103fe20121dbc44d1a6e35646ad8b7504b6216c85d8d5d107222b41a98607016a0edc63944b786ba0f6e3be879b08f6443428f85cb1d16357467c8d590cea465c353853f10160e543c3870d0d2e271215bd36d056e1f341ed449f91fa127c9d9420386f204c41018889096e0f662e5869906f23a2c489845f0efa0d7415f8c2518961da41178893016a239417b82f902e61c6c22083d9189912de74587c50b961a643be835d096e153669584c31a0912de22484b71afa36fc5ba885b107222341a99269294912de26194650eda35e2152c44905490ede17b82f9044a11041ec42a594061bf2101c20302610a3e1ca82230e364902101c5cb0d320de474589130efa117c325835d221a465c1ca81370e1a1c6c3db82f70b5a04e426e86431b5a16cc6d7413ba466059ca2e4131896e080c036813b02623304659828f284e2fda147c2fb19d244f411dc25b19cd04c60368203096e04ec11d824b01860a3c22e8351284e0bec3ca860d0ab62f8c626913d0e621cfc19c8c4b0f6a259c31485ad02621974755428f88ba0d4404a841b0c1a156c39893ee8497509c60c423b86a208ec1f785d084774c3c42690bb08ce1594a01952b18ed04ee09d8cc1284e0bec5fb8ea519d104ee1bc888906a204ec210823b06f2509c17d860d0aae2f8a11dc4670a9a0bec63b8ea5192504ee1bc8889012a17142e8869d01860de4444844906a2509c3ca847f184a4f54625836902760c8415282af114504eea138c470a7e4b3c33d860d0fae30943ca88890476092c14783b70ab604ec44e42a5a59e19d423f860d0f2a0c8421e855b0ffe1cc43e282a48b8b17442e2469da46643f434e45c5812a0d44987884d10a2225c447869d0892509c3ca860d08fe309462587d706d2171491494e68d3b509c3b48c248ba3119c9ad45c58d3220043ff876b0f8a1f2ca5283db26dd1596967869d03ea037c4128019087a156e3cd860d259e19d406d45578672085c9b98233205912de2a58203840601b221fc21718ed10ae3cd842a827b44f4625837108ba1e6c3c188010ffa19d40be88050e621cf43d887af027a16b461c865d098a12d410f442b8e7217441ec84f50f9610fa09dc68f216223340f5815508561ebc3d885850b5a0d8c09d813d0aae30e42108dcb0a0e3ad2215c6990ec21fe425b855a86f71e6c13b81330eee1b8c107436f88ca0cbc1b785c518310dbe3e0842b1ab1080e3cd856506de0dec6048d0519461ad425091cf235612048d680dd273205fc3eb87370a8e18bc69586f519f2117410146f5848246fc919462f8f361a649b983d686f70dbc2b2879b06f611741b885cf17ee4fa431745cfa39e12048d680dd2732173a317c371227a11743cd8545115e22c443c8819018640dc3b087fd0f8a05f43c880dd184a312c9e58c4c86f715941b7844d06f630646598d37065e2224317437b8aca0dbc22693bf0f360dec5fb8cc10d6a12848e791ab235a03740bf87d70e6e151c1208899111a4dcc1eb87690d32339a1bdc32f05621a3c06186f5115e0dec2a246f5865e1bd2391c3e30c5d0dbe2b293bf06de34143918ca286df15943e487dd06e20dbc660830b19d11f262b287c886e324e41b847dd942e32ca3e4c36f1982256445690bb28e50dbe197836e8acb15943e4940b18111f2628f940b17ee30643e0c44d065e0fec34780c3229a22bc37ac83906fe07aa2b2c51f08ce159467c8ca30de70fec9ad45658a3e0dbc1978333196652fc62c451f8f361bcc8cb87e10de90dbe2268467091622b485d8b7527ce338a161c44d0a3d0a9e34780c32a0a214444790b107c60da41c382c326bd0a9615282a6868f1144a3c427188a248c43e3945684a33674111d23124ca05ca07bc3e3294900961aa91cf2356502c1b780f701e6)) (q (ReplayFast.packedGroup 6 0x1df4002404188be1f4ca0d80410745083628f800e83ff1a3ca5541d9a0463d943f48f66819724a48c6400f800a4a7c00280cb013a06cc007948303b1032e06581ff1a8635a404e83e7036607662118005013a172c34c81d883ff032c1068d5319f200141ae82bf03fe3062106c0050f52027406581b308460fe410640cb8196001425b809d036608a4101c15d0e2d032e04e82031a22350c6c8845102ba1a3c06581e6840700141ae809d0366520c10183db08ce1042101c1ed1b6a354c1528d2083b306cc0bc820d1d2e3d820c4c1dd03b2025c32e417386ba1df4376809508360adc760413d8d320a3204ec00508be4a2c00282bf027a0274002835d0efa117c74585cb0cea1a649679255186235a46cb8d9b1a2203bc24f8d9d06e205ac05a8d691b3622240b98d4282d70bdc17c871b0882457a09ec00500da027422f813d04521e6c28f877d06ba366c6a18e8b0b9644348cb828f1b3904f61ac91e0813b001415f800508be4a2c04e4131800247f204ec09d0906001474585cb0f8a19d434c92cf02620edc6bb8db904b60a8c6dd83711aa504c60028e8b0f361df462083d9183205f43c8813c813b001415f910d000a117c94580050262003c24183b7013904c6114851f0312354a04ec483000a310410184b6800b001422e928b013a04c400281b30a3e0dc4064913d198233a411d8bf68263027466e800500da12540988cca813b08dc04e40c98a3e05aa04ec24d03660014064809d02d7117406e83710f2205aa126c0c9000a01b4125c45d0f36509c25085ce8193032404e8d691862001422e8371227a36746cd849f01be365c0778d1106a207de30687950ab61cfc19141458b5a0512065c84d21762dd46cb40c9819206cc0988c41013a032c0988005227a0dc46dc825b1b750326002806d013a50149ea844b227a032462583710f8625fa064c3710aae46c434b409d8a3e001203ec40726bd001611b807d000a06cc04e85a71966332c4ff82510f8a339c15185b319824434674409d999604c466e407d846e032403e82711a8600140d981311aa501f611b800500fa092c064837b013310ac35a91ad01ba473c3c885470c5d01f60648271049609346b48369186200140648889089e06cc1688351013201f410b81f70d32215404e41f786a200140648d91018635a423588890ec20b6c157809d8856006404e8d9c81330d446b480990ec21e6c3ca82770e961ec204ccd9101860d443478369085636746cb81f7144e14fc06f88990132493a168c005019209341258c31111234446b482d108563672168c3692542365a126c0050192092c12682718b4e09463bd879b251609dc21c8791100e1cc43d7424d8366032c0988c411d4a10ac6dd424b84520322120c6990ff61ecc3e787cb04c5067603a912082db0dcc0b69266819308dc064417386d209c2064c0c902e634dc6ad819d19f20bec125825b1ab906764448d43065e34dc2318005033a306425091ad01ba473c8d58d5d1ab21f5c3c380df02fe1a948c385b5250d06766a182df0a8905ce0648889000a06740b98d9b1ad20da41a384a11b3905ce002819d019222240d9879b0942509c8d680dd239e4dcc3c3879101be009c3dc89ff026236e46908dbb065e05ca0cec0c9111206741208d9b1a2235a417d8369068e3672120c19d019222241208c251812312c1b482fb068e3132120c24105f61532120c79b000a06cc120877b0b4e27fc94592f7087206bc05a824d1afa3a946e1424d845e16cc6bf4241826206220cec44f01922224158819d1b3630c46b487c702ce11ac1b484b0833b22240ce41c5a5ee10e40d740c9800a03246a1940b18321e6c2a58cf9065e0dbc6ac8d5304b2169c4ff87870361032606481c4838f18f46c441c58a96443469585b31a5906663a8853b230a0ab2064c2ff000a06cc3cd847b221a1b14a0581990ef6169c4ff928b035e02d406482ef038a09446cd41c585fe06742e8824d05c906c6389852e835f15b42b58137101106762a288ad115e42ec41c82d528ca2dd462541998312080c6cd870504a106266dc85b31b75032e6b481311aed01f663d81311911001611b819d000a01f45c28cc11966032c27a8ce319d206140cc40cb88462e14659815d19960fe46608bf70302130203ec0051966067466084c319cd00160ce807d1a862e8469b80cb1ab600140f68d3708c6112c12582a719f21d843bd832f0a3a1582002cd43174234dc0658d5b038a112c17d800519f21d843bd832f0a3a18aa065c463036101f60ce8189035e071c0ce8423176a05746b4836907ce05e46cd863f02c209c47bd8893016a1c1433288e51b2216b403e877b019506be34c80dd054e13d43bd81ae838f06240ce82d10846071c237942707f20b1c197824128b613d63cd91ad000a1ddc27a446f87f2509c9df8d05065e4d7c6bb837b8ef60a9a0e3c2d107f2071c2229427098634aa0e3c15d02f2113c6be87c70c7e51941da869d038e3dec42885e100ee199444783630ea24dbc1c642d1975201b43bd84c3179a0a9e3cd91ad01ba1cdc13b4189833a50142119441033a071417d8188841b05e40ae8f6083130674a02842303124f540e2815d041a3d843bd800502f1083610682a7088a3482106cd051aee0ac4197820c83132ea45b7818905a10b7e45690bb16ea35620e2c7c30389) (ReplayFast.packedGroup 6 0xd02007c05b19da016c00781b3004a2fe450f80f3021a024467a842b19ed0246226868908ce1a8c31c89bd01222b9c00f82dd120603b407583ef107202e40f4405780b6015c6768c950d12009402d8bf9001e0334a9f890121764dec07840cd80b633dc0668cf502171a641a640cd80b633dc0128bf90d4626f44818839261e23ac678405780b600945fc8689192a03cc02b953f0616240c675883908f64c3ca82879b19e202d436289ff0ef6169c0d7405780b632540128bf9143e003c0d98cf700ae33d4215800e80af119c34486a30c7226f4573857705ba240c02b83ef10720332079c05b004a2fe40078b0701e6325425e815919da1a24085890121764dec675841324fd056602d8b07054a03ce02d828c81e34ae467540918d12119c3518901120642ec41c90a703ea42a4846816502b203c2042c32b0281016e00792c500b60dc43168639227a34a202dc02506e203cc02d845d227a4a2ca79405b801e1a8c35f890d116e240c41c818b08ce0b7422e851f2516016c0c6809102e6061c0428c5a831b06340c388a919f9063647a8d1e80b7016c04f418b9a1e062c4808625227a34320c5d0bb26f6147c67d40f397fa301c34f80f30d7e243445b851f10762fea079c45d0d0e4a2c60040cd88a6541405b80b983ce00bc0c54091812242a441d841b044205548ed8d028123319c042c4050aed016e3f5830b1611003e0078b87068a552c0078b87004a2fe40de8cec801f009400780cd16c21a2402d8365216e02145c88b8901aa2e3c2c48b95030e0f4a042c085059602440d182b6810b0094007805b08aa03cc5c4933f221a44f424e80b9010903ce344802516c21a8c35f890121764dec4758b94810b17142a7405b81e61a8caa580550a7a2aec5c780850d0e1afc48090bb220e179c5c881f100b606a2079cb61019b552c02a4099882e21a2007c0250132003ca1d80d500aa2e545b08b8f010a119c34382dd030e147c5c4400f84be003c3bd941b17fa2e2c68680cd0d46212a066cb8b193215bc6864099804a026425e8085018a0f0204cd43b04be01545b08abb16f22e3ca60882c812319143f840858be60ada012c025010a026411d80910b0633b2048c24b239e46ac079818d03220244066423b810a009411d8ced24aa00940428099047633b49b08cf7160e325434492f31072240c085c62d021633ca12fcb8b0046342204cc6b5010a0264064825f170d02660428025019233b2042c31b0606473c11d8025013a026492a8084813346ac8e7817f01be502c2508d411a5e34f469d87d90132037469f8787262223bc37b431b8606160c012823b06362e6c0118d3a863708ec04e830384760094181831b24aa2c6a18dc30324aa08ec18184bd004a34f4344953f1202441c34f933f01ba0e9469d430386360c0c11d8025070e2c6a18dc23b060600941c3831a860708ec181835906aa2af21acc3030476009425e86b506b22e6c344869f09ca1e1c5cf848f1202441c378933f17390d661818355a67e0152181c6b5047600941818abd1636097e12f80548637329c26f8d3c86071ad4012823b06060c1665392e71a790c0e1818b7b25ce2e7a181c25f06890b969d8955a85bf186c2cc85911a8d0b6e3c78d9285ab4bac66f414f8c5a5482089c56727f619f4a0641058b324b92012c28f004a053c6788113281633ac23184a119ee1a7c343844d0209053e147809d029d044e0a78025051e2e1c04e8054820b18b408940c78c5a050a012c105029e46ac8e780f3032202440c686b509023c0ca0584a108ca0a3c344844d013a0b5435082db06ba031c0a385852a821b04199890d116e20ec2448c6b07c2009216dc46505b618b40a18577065e0fbc65242db9aa2285c65842d59aae34d434f862d05a30fbc2bb410588ca0a3c0a78689089a0b443508105013a2e7450b82bf16f50b46232828f029e0b441a28b9e85a3169c5cf89c104a2355204ec0dd235a1cdc34d84810b4e1e6c4ff82510ef606bc3dc809d0faa24b43db42b78c8a18b45ca428f856e0322066c6b509023c0c1ae80c7051e033215bc1e504950a3e0a3879d01b9082634f8208829f053c11d8b07051e0a9664a84bd0c5a117c226934f120620e499e928b19e10a3e0a7823b160e0a369738cf2829f08ec232814f16421a8435a8689051a2bd422f84bd0c5a54fc2bb814312060fbc195883916324234114877d016a05ac3fe428d889a2c84350846509060cbc50b8a410286204c58f81550c5a18e430d809f27ea2c8a0a7c23b089a053c20484bd116a18b447b934e849b1e1c06e423b83ca11743cd83710b9d0836316809e83df1adc49786632021053e344844d2166102445a88f7091e32b20a1c6891231042e2c886768043060401081ef060a0c0c94e40d18c9a2422046c4670585022e2d3919280971e54aa4847f09fa45c421e926b07960c82020d1ab0902124c8e791ad01ba0c6c0a7403197ee190c60c400f88be03443c283f121da0d7401892510b4e110c22082b523ea012c007839923de01040a381430c160234085400f88be494415a85a706ba03443c283f1028e050c045810a800b001499f800e819b03349ca409d825e473a007c00f253e0012007c09d0366083400788672879003e002800f047647c41aa822108be20043fe9341269a19d43e683b31016202439b80268477))) (q (q (ReplayFast.packedGroup 6 0x1a241b18bf317e2092ca3243638c4600dc1a9c6bf0d420c4608f8c42806f240c4868839116e51944ac88dd0fa2308c5ef803718090b6e31182db061b1a8c23385a706190b6e3118007003e30543448be70b4e304c3508157073a003c481835105b50c3634481430d7e0cac48182db907212b484642d5812a0d8c0a042a99082362a003d1cf05521ad400386990f360a9c06e91ad0eee1cdc2a383d685530dec003423fa5ca1a2458f8b1b01864b8c1a9401d8cb200720abc465065e050a063c5970d79001e06383cb284e001c1ec815726c20b6c6864157818e0f2c00383d9078e0f4c1ed4007a84e00941e580c703660aa40038157193e1a2419b84e3091e337a0abc0250d1203061fd89ba800f473c06f85f3004a07b43448b0112d22c4c1fd84650fa20cbc15894e1148222b406080b702ae21fc188830d0f0e4e3c10087d7166215fc11f80068553509c01283cb018e0f1c34f83e905aa327c154846507e30cdc0a142d58d3e009419e84e30c5a0b5436143e989062c4c10683fb10850f6e1c38cc687b30e1c59e43d38d3e143a1e5d427004a047ea328839120618e408f8848874711341d143c7870e027a1dbd42700490ece1828b1a87470cf40fd424d882a4b42063c387053e0094228824d0942502c0638d7b19ca34a41d98d98818f093414f801f018e02741db40c7853e0094a0583a3078e031c66f827f942e36c2063c69f018e336413f8cbc818f119434f832f018d0f1e64f8d0107963472126c387053e0094a328839115e502c25089030c4a0f1c8e780df003e093404e8d8e8797118c1f1935a878f256468187d1197d0f061fd872a876f0edca058387004a473c06f8cc71a1a35946c9836908d203743c386f72992234a1dbc3871b1909360128cc91b2a48cc4269107049a1bda1d9c32f0e450e9624091ab0d6a1a6ca1389ff1216178a1d1c01f01390d1e1b483e9068d0e662c9858d18750dbe89e83710cb90d662f2875e868716642c98ada8313240c4868839116e1f44a8f402388da0d6200fd13d06f2007c01185f3004a0624624934f121a22dc481883900b611741b7930f0fa20d0c9458c2886df0de400f80230be6009414692c517d6147c1a241898a3e0de400f80230c5a06220d3d37b217a1f420c4c36f06f2007c02d846d034e1a2401185f3051a1adc98b934f05ba03bc481890d02fe061c41c88b72a761f440aa8d63083206221b7c379003e008c2f982a90a3e0de400f802300b611b434482dd030e4c5c0778cba834f147c22e8379003e008c2f9802506de31249a78901120620e4463928b2a4a4bcc5f98bef034e2fc21b7c379003e016c011868906de18b41b9c46d262e0b740778187165d0dbe344862d29bd0d7e344869f0c5a54fc97589032a1a2cb21acd4df05ba061c57b4355987e2f6ca9f8339080a54e21a2cbf525c22fa4316869f0e310ade34f86890c5a54fc975890d107a2b520f9d53f1b1d033665a814d1991007e89e9427051a07cc00f82b705f6147c5f581f9019a2fa49708718810b02d4042401f803e07cc17d82a98c5a0aa200fc1f3051a0adc351845d0d121afc48090bb0f2a0bec28f855b0c1a1cc439f834508ce050c195801e83e7509c0f9868906aa0d64a1382fb18910d66a13845308ba4a2c17d851f03f21afc481890d107222dc9879559183d0d5614682b70a860a3415b845d251630a4407818a83e70a340f9835508ba0adc344879505f655242ad820d0e7e1cc41a8801e86ab114c344845d23222b9c19580df03ed07ce34486a308ba0a3494582fb0a3e0adca7c86bf120620e49878d6103e6363a1a2c3c719910d0e962828c8683123c5f8432d817a02ec5f7431b8c72359218cc1870fe5007e191801f0f690c5e0e691aa86070d7c5a642d58b220b5216cc51516710b2e31c8cc6856f115420c9160854b02f4359428da27a0a3205cc0d50c5a02e2146d43b01aa2f2c1e0427d974e4c3c5be4275a6e6454212fc6a103f21fbc610424b90721a848a5423b96ce4c3c5af422188a60b64a8241f98d3e07e210fc3170c0907c6a2f890283bf54c410f8bbb107e22fa0dbc1b704ea38420dbd06f04fa388a0d2c1b7034906f631d9382832319cc2b485910ce50636229868903cd05369bd818721762404925953f0cd21ae40a64159804644f42f9825681532d949bd8ba2804702a492a81590152008c24a954b0b9a000a011c0a902b20094007954b01e601540118b83261e0c64426418ba5d24c3a0b2c331123d056605492c502b1004600881de82b302a4aa580d48133115404c402380462db2054c371013e50ec007802502b2062c0c681910d0e09cc0de81732a323234054844d02c906f634382730347285c6704191813e1194343844d142e2fd40b9951917c2312419981f910210636343802316da09cc5e3418b86e2003c0ac8025185e1a1c1398d9482b30dc404f943b001e009461f8d8f089a1a24079815919b654640b98db7190e18e40b2c333232105660c98db281e701545e040f188da4c5c8c880ef065e335a076cb751b2503ae158832d2531033631c8bf2817301545b640a98c7236f2048c0551765015e0aa9110803f037c1a1400f801e495402b400f80b633b40128bf908ce015c16080f3021a1a8c50f8689089a003c316953f15ce050c00f82dd1206101441c81e903ce02a40178001110e) (ReplayFast.packedGroup 6 0x53b40ab9471003e32b42c68ca901d626f4657415788ce113435180df03ea42ec456848b0656216c41c8689211a02d4a76801f0b0a1dec0e1413f800e055c09f816302da047c5f9822908560d120b6c157027e001c0b1816d0d12001c50b8189023e54fc61e842b187d05b616a8c0082c7007c5f38c11142e003a09fc00702c604fc5f78bf10936243445b89590a962fa209fc00702c60bec2a581f902da118c1f1935b027e15da0b6cc1f031a30820b1c01f04be235c16d41578002001c00f85a702ae2f9c08f825117e5055e2d3801f025f09442d3877b0f364a2c4ff843925ee06bc09782ef0e0e406a060c18f02d900de2d383628003001c00080370182144c40786890d82240c41c82d925ba068c51f8cc2818300dc0038001003e071423387eb02c6001c0e287eb0d461a24060815709361afc57e8193161e0beca8a41c58d1203640e2832d1d0d07163ae8a3d25c654920b1cb4b15fe20c49ad40c1803e2bd458f8589047d00de0038001003e00dc407808b0182068c0b18cc525ca161408f82511b25068e00f830481832cec58d811f167a068c78280ef161500de000801f006e1a8c23387eb018207140fb88310aee09142d0825083ef1fac215822903463c1400180ef07762c220e2c7eb038a047c5a941c58fd6119c3518f0501de047c58982fb07f608342bb40c18fd61134344801f16422bd40c9800f01822c8c0d1c79508fe068a060c4670d4618e41e98810806f1a240038001038a072401b81f301822fc20f9c00703921a24973848f121a22dc4ac822917d100de0e48689006e123c18841c9803e2f9c9738c12838b001c00f8ad3159e047c56f842b04520adc00141a3a51627fc1148019087a1f2c10f832882c7039478240b788ce1a8c1e0408b97d630ac9738ad6800302dc000808b038a07dc078c01f085608a406680f11a7a36547528d6281e31a24078849b03e503c64808903217620e45ba930f1a1103a669d8273001d02de0038001011607dc1388beb17fa30a46158189093502165f58c29261e20e4481849b1855000604581c503ee03a400080850d1209cc23386a3061a0fec2bb862d0856068a042c00f010a02dc24d8c9c816f243445b89590452325a042c00f08ce1bca000c30f089a1a24233800119ae092c5ba8ccd10b642ec04b85ad107222b4846808509150006344844d061e03c423386a3021a007c19787d10326072452088ad115e3534546816321760dfc85381f5016e000446d839c861f119c351800f07f615dc316842b1a3d03a60fb80e9000e007c16a8465142e2f9c5f8861109350b565f2818d180503a600381c503ee1134045801f180230445f78189065e1f44457837f016a001c5f78c010fa222b443f82b1065e215c00f8c110d1203a461d86c10b0a0c3c16a8bdb047a307c4158354861b1a2400f800f04e6285c65642dd8d0e09ca16dcc110936304a12fcbe7261e30420e2c271011503a635081f9105603a2098c6a104be256460940e997e2300c2228c20805f1a8c34486bf120620e400f89f9194e3264253951b08da00bc98b82dd01d204c20c6c8b9261d050604b84bb0b464fd429984db02e104fe3168c3e81d719644b0408b803e04fc344827f0116071466380eb1b1a063441c89030936364a075ccc70b4e07dc686846d0c5a366416d8d85012e364c5ba80ef10b6217c41c88812a0a02d416a814118f20cac07582590952359216dcd93049711b4077858d0db5071631c808a81db2dd424d8d08811704fc13f86a30d12092c00f86bf1202240c85d8839038a34fc66384a7031a02d42d382d518f2022c10b82db074240bc1a880ec85b71dec81941c5827e09fc35186890d7e240c41c801f038a04fc13f86a30d121afc4818839120242ec00f9465194e541405a82db003e169c16a808b027e329c13f86a30d121afc481883904960d440a083bf012e1de42c68d3c84ff001c00f83e8838b06341ec413f827e071413f846703ee047c64f9471115a42ec5ba8cde84ff007c6578689000e007c13f894f0c722b9a13fc63907ad0716186811f038a119c0fb827f0de6347213fc19304fd07162d3801f03890e76320859a838b1a2423383fb29c21dec94589ff0f3602d40e2430d873a007c6aa819306190e7631c84670d460f2c0a1435388ce1a8c46c431987c60c620abc4670c2104fe003813f02ae0d4c01b811f187a126c62141578d120e7209fc157000e1a241a98449006e047c5f98c430d421b042c68c3703ee30143e8832f115e0dfc05a813e86a7001c1e34157800e1a241a98007003e2f9c60986a102ae0c321e3c01f0c723052125c007003e188c1258689078e0fa435186bf120620e41ed43e9981a047c61643db831a331c1ecd465194d0636987818d1b1a059c69d43c78d12188c1e386a308ce1afc48688b728e2188c34486a315ce119c003801f02860f2c4a783d788ce1a8c0a183d3865600621e5c32b02ae006400743c784961a243118007073b0e741a9c353006f240c01b883911c50e7600f8be71822285c186c00f03ef0d4400cc019087a07da0a2c0970289092e3118007003e092c34485a7101e1afc4808903217620e43df830d28ca129c6c980b516ea205468643638ef60d443ca87b2861b329c69e950516ea02d440a800e81db03b468642db801e2dd469e424b8c460c3416d8623000e)) (q (ReplayFast.packedGroup 6 0x1e6c745817306de05f412a8791114d03a6320810500020d74344845f0efa172c745928b0cea1a640b580b502661a8c35f89031072423425380e91a7904ce34483990d86240c41c908d0f7d04c632086b70452443432e9010825f117c3be879b0b961ff43d987b70cea1c343c8875102fa009ca2987b922dd041615f800081ef1124199928281eb076c85a40f3821a0a92048c0d50121031e063867881e31aa44e240ed889203da01bc449006d033606a80f2813b50ec04e40af86ca125a055c19100d902563518606810b1b9c362405b801e33e202ac37902b1012e1bc805a805b06cc02a4023889a07ea003c45f294d0006042869901560004025801f069a02540038cdb1962338400186e50935001e04a800108b2021434c8801005a1f2c23a80070156012c00f80230cb208a410787910e92201c39f82ab29ae02bc2c287b5033e0334195834f00ee2bfc66b8c9d017a0c02066c5890b222bf2057c6a30d121b041c289010f5642ec8a3937b18a1008e04a800108b2021434c8801005a1f2c23a8007009602ac34486b70b6208a41078791100e1cc43da834f029a18b40118c96800f02ac003804b003e2f9c5f78bf108a2126c4818839267a0254a92404b810a1a64000804b015603b435180af019a4b9c9728597069a36ca066c08501da012c05580010d3202bc1a68002815f0534114835e8157552c000404b810a02bc32c8001000e025c1b285ad028a051c05580f5083a033402580f0819b025c32c84bb028214cc399853a815f021404a80af01da1a8c00080cd25ca552c30b40cdaa961a6495b8b430ec248945a240af826203b435181050d1202540008085000e007c22c954b0d321ffc3e28641019a04bc35f8aef015e2412098d28d000103b604a800101da11d404281310cb2001c00f84592a9610ac3cd80d92a020ef47698791100e1cfc15580471d2a085c3168be082630004aa58007012a04c435b80d92a020d0c2d88eca82632b649738c3481db001c07640af903204c2042c085000e02bc5f9809516021a8c00f8caf0002552c66c86870b2e1b9436040af812a04cc34280850c7202bc000801f027e2bd2057c6a30d0a02bc35f4133800e021400f811f17cd04c61ff87f6810b021404a8001000e04c409986a32a96031c9724133800e000404a80850262552c34486a3060620e448186790d8104c656f92e71885021604280950266113c31c8130810b0254000954b01b2021405d8e86810b025404281330002552c06c800729fa19ac76982230ca6000a099c0012a961a14003801f01da04cc31c813fa9be50fc00741338c7204ba076c01f01d5021631c8685012a0004003801f010a03b4aa592eb0a621a8c3b740ed8d0a2b6458e845301d902163428095010a166429840858002552c003801f025e113c04281318d0a03b60b380ec810b53f456d8167010904be56980cd163d03e607c94ef059e177207cd033199e41aa008c01103c103d604b80111d8d03c604b85ad0d160512076c6a303e21afa066c6a30d0e062a04ac2370001022e29482d2810b1a1c2c984b50c6e021448186bb0cde19b43804085918e238433840358d3e00d203dc62d06a500de2318486806b18b446c402f806a081c1d691fa80031a2404a800101be001c00f880f005e00dc04585130db61b0440f846b1202240c883883905b20aa41ed92e502ad00de0038095005e021401b880f0002037c34c879b085608a407880cd01ea03e496781710cf601ec311814f0bd60704099407b8d124c5c35f846b120654346b04037805e0254003880f0d12000406f801f04fe0f6c42688392176240c0fa86bf08d611b401b80ed1a1500de2a5831a805f00dc0008007005e041c0b18095101e1a2406f877b04a201ec114801d0b0a027c0a78397030e207a01bc02f0002001c8bb9181012a04c48a9801f02f63a1c7b68167027d00be1388163012a00040868549003e00dc09782cb005d058e04a80070002007c5f5812f0115055e6618cb50a7e06a441588a50bee332209fcb3d0176331a098c01f076504be2d3812e812b04fc09886a30002037c23381f5217622b43f58095003e51c457a413f8262025434486a30002037c23381f5217622b4492885b107242a4846844d09162b9c31194ed003e0ce416283e102aa04fc1be8816827f0a1c85282de8263001c04a81c5012a00040038107012a1a24003813f159e04c445a88f7068104c609f8007012a2b3c00f8be712b22fa4098859917da4e2c0ca8bd0826304fc003801f17ce0254567868902622fc43608903107251940f98bf2827f02543448007003e04fc45788b5107223dc854908d25ba0c4c0aa80b515be1d7435f86c10c4616148928702827f001c04a800101be007c09f895911ba055c00391772302058c05d833d25ce39d41a58bdc82c72b54566938b0e05055e09f868902ae240c09886c082af2564344883925ba0c4c56a822915bd04fe226868915a602ec96e88c1067a26ec10588530866118c1e2887b05a6302c2cc8279181e4e2c5ea40eb83922b4a04ac001027e03ac35180df08ce07d485d88ad10b61a24573862329da007c04a947119561624656409588ce1134245832b124a0f8441c801f261e0ce4a3885851a9a31c42c6809503323512075c6a301be119c0fa885b107242a40aa8689217622b484680b51202) (ReplayFast.packedGroup 6 0x12202bc00100922b8c12d8b3480ab0cc4661402d800200b2025c00101ca038c6934035866e11949d49386805b10fc66040258002365a00fc173083249fa007c4010c8d00060168001003e0a3422d804b018a003c1718024801f000400f800f0efa0f3a007c001003e0a3402584bd0c5a00b4007803508ca1a7c1f88001003e0a3402584bd0c5a00b4007803508ca1a7c02a868906e60b4456a40558a3e000201ac00101560a340258034800300b41db8001009602ac36a805e80030154055800105f602bc3ba4055805a003c02a81071e0a05f407540018002015625e869f005a1e6c2e5877d1d16117c32583bd020a18b433a8683001e1afc4808903217620e402a84650286423419580cc80ab00b40558b1b0e12303201ac1071e0a12fc099402d80ae01540448057006a0dec01640358112015c1bd809d0892022405580d5013e02a40008689006a54fc2318903107208a413e40a98f52022204ec08900ae0dec044805701560a9c28980dd0f3a402a044c089080219140d9805706f202ac35b817902ba3d847b291ff0845022602b808900ab027402a408980ae0de4055808907f602dc05486b70be602e400084a281734cfc08f80c6815302241fd805706f202ac05480b7813e12f400092f90ddd02a604483fb00ae18b49259545120624144868839103222dca388465284e46b40a087d7067a497464f942f267e0512044c0ab011202a425e8001023e2ec2054c0ab0d120de434f862d2a7e240c41c818d0322117c9458512811302ac3448089097a00045bf8abf15e614c2044c37901561a7c316924b120620e40c6819108be4a2c0c5405780ae00b40548271011102a602b80ab036610041bc872d0df2027a044c05703660de4101405780ae012c02a8089015209c40c440a9889201541bc86a30dfe22b445a90bb11ee26f4138804b015602e45e28b751725022602b8055009602ac08f82711761015e1bc80ab015211241fd805701aa027c04480b70d1205ec01a953f020a240c1928856816f1a642e58194811302ac02b80d5013e02a422483790d12022401a8467156e063c568405781520fec02b80b70332015c34d85cb02f7000412b40b788921a240c984bd00022adc05b8ac680af02a41fd80ab00ae05ec0ccc0c5032b000434487eb13762d7a0bdc0ab0152015c1fd8449013e18b40bd86890fd626ec9a78903121a20e445b81e9091a02d4195819508be24d20cac00116bd05ee34d85cb00025304271817b04a1015e1fd86890326027c25e85b700022adc35186ff08ce22bc2bb88390c46015ca9a41938d120fec2248089006a54fc2338903121a2adc5688839116e00040f4848d08be0acc3c280b506560be20c5c11f147e363206ac0d5018a0002054c18b05f602a20c8c00125d62dfa054c689031602ac04f953f120242ec0c880af015106461bc818f820a00020c5c0ab031603140008b7f16ca2afc5c586a3076106363b28b3c83171a2408380ab013e54fc48090bb0a721d6456b4189823e2daa0a3c147257905ee2c285a1125e1b0a055d54b00aa00b40bd80ab257a051c805417d81de038c590417ba4aa00020b9d26328860d6c220800682e302f4661416d86961a6412087fb0b621f3c3e587510425058e2a0885282b70ac491b4159a15a129a0abc0650355053e235814d88a24f1202bc0572a35051e3d587a504d105162d98d1c828316cc589413f9d161df43dc864b0fc904ee1a490f6827311241fb833f090904ce58584cf15ad04c62249282825f1124a0b40ff8a8e1a02074c00b098d033605a816a8197113c10b836907ca04ea048c18502b501ee23d879b101606c429786750eee1fea02fc0550b4e012c128825680ab08dc025805f005a01ec5c5809100aa152c0a68ba280f7012c016805f175a015416e8bae80bf032c03d804b051a0154016805f0172112c5bd40cb80f60154025828d089202e623386a30096152c1a884ab0032037ca72407b8096015406a802d00f62e5406682dd178d01ee02f804b051a015406a802d015e01ec0078b7b034e2e6203dc04b01aa015405786a3005a112403d8319174d02be114825680f7112403d805480bf012c06a835d00be07ba03dc68700f50156025828d005a01545b18b6701722da424d8903107208eca3285c916d5015614f80b9009600b402a828d01aa495405791ab01ba46b449480cb0f22183c8109373047102e6025802d01d22d9407f8b61009600b406a8b6d025e08ec41c890301724d3a097c04b051a041207fc04b005a1a2406a8b6d051a2d8c224808881d3509c025802d00aa0afc016804b01d22eb45bf818d175d03a607f8689089204bc04480e8825f119406a802d0412175207fc02d171e2de40c68b9081d303540168bc70b12033202ac055004a2d8a044c4650069012e000835d0096017e2d6812e8097000407f800124aa04c4351804b0d6e117c2e5928b0d320224099811f0c72003c074846d00be15dc69c41339b4e345c16e8da08113172c34c85950cea3a2c3cd877d08be0d7428f8085221a465c0b584dd0cba0e54386871b0f6e04e470581b720023fd48088089202d04c602580010d6e0afc2e58bff0d3230dc08f863901d2303a025c001009603fe07f810588be1df4325855a8097000492a804a81d3147c082404b8c82000435b813101d2012c082c35d0efa)))) (q (q (q (ReplayFast.packedGroup 6 0x28fc0ae845110a2223c1c6821505ee28b40f4917501ce3b72079c01b02c2552c22c80f304720a1c146829f08a628fc944884d02b60c12079c0052a9603640b081b3035a0b7416f823b01e628fc347815d08a2214c42888371196223c0f4855926ce1eec3b08203041a0b8caa780a502da1f141f08179071a0b3473241ad82c2552c0d68269045a28fc05e868f10a62144465888f10c21f14aa787610ab208da0d6c161035a552c12f930f10a620dcaa5825f035e1eeca13805a835b114c002954b070a036422c81b306d20f9c0ae81e310a2223c1c587c50ffe1a643de4161aa961164002831105de095c1b483e702ba1144347951b10a2223c1c587c51d161ffc11f869902c20b3a00dc01b000a50fc95d82312a9607b40d98475020e512417383f505e60c3c0f981c9047a03bc7888ee1084a0dc40d642f38092109491f42e786220b74171820303d2012c236807f066a1aa42c5934a8463552c0f681b303020ce495e82dd255a0bcc1ad87a50f3e036438a82308037001400d8396804306cc0ae84d88037060423581b305ce006c010830080370c940f680490b56108c00d804b1de500860d9832508d607b4187805704ae0da4224802080af44f41b882cf00ae027a173c1b303da0bec306809f035a1f5c2d582e7227a0124167439785aa06cc188804905be0fe43774395a7f207a21c4d0bb115a1bfa1bfc44906fd00ee03f803a86ff02ec1bf42d782ba02ec7af91c31ce90b4e0248a3f049507ae1a49112817f01241a8407580ea1382045c395011602fc125408b872a022c05fc68f1375022e347808b072e21f2045c10d0582031406a80bf072a1a3c0458167056e07ec22782d705a61d8421a86990d1e113c0f5838911260e5e85892dc83d71f143fd408b889e022c0f54395821a02aa1c2c0bb01860bba1bec2c101764caa0b8c0bb02e10dd6762908f0aa641da1b9c74b0cfd0dbe02d833704950d8e13983370389057e0af825086bf0b540e0815b04450d7602d946505550d4e0f3868d05950d4612582d509860ada0f3c44d285e079c12f816705950cce1908301061e0ccc0f9434d84e607149f582dc825f213c0974343a85e0b72178c51b21f1087610e94f6840b1134102408788c60faa031c0870cce018a010c02105e1099635586510c9d04d6239917f0d5e442409a8264861b11344f043098aa63b4a178c181061108361a7820c8117214c428887b111e022a106c365061e0124187835b061a02ec1b0820d00b6085c1ff94d50926552ca6b80d91ce1050e0ae947d028500ee7b08df928aa00ea0dfc1b51be206fc7a841f5a87e0c3a0a1c36902ba5272075c1af050e03bc02d40b9800a02ae1a680ab06a609e2055c3290a3e0ca405c80ab0686017c1a8844d081222b4194910d013e02e4055834300be0d4485d938728160fec14340b98652502c194835d049602e418083e104fe0d7c41581430fc603ac15b8249204651940e087ed109a11b407182f1217619b40fa435f86520d7412582a506ab16cc11482b686530ca41aa835d80920c021aac32907de01241884353838e0fec024825486a30fec02d434d880e06cc19284010a3e092a01fc527007e132a1a2c6ab245d000600093f2868700042e8406d800201b21a0c0010ae50ce600087c286630004a2c432980022222192c00128090c8600093a2863700049ea431980024efa189c00117090c460008b34861f000458b430d8002328a182c00118110c0e0008b96860300045a042f9800236d2177c00116a10b8e0008d0485bf000469b42dd800235da16dc0011add0b560008d6885a300046d642cf80022d6a165c0011b710b160008c4a857f00045e642b9800235f215bc0011b350aae0008d2a8553000462642a580023672150c00118710a7e0008c40851b000461242878002306213fc001186109f60008ae284f300045da427380023642138c0011b1109a60008cb284bf00046a9425780022c9a12ac001174109460008d5a849700046a1424580022ea2120c001177908fe0008b0484770004660423980022fda11bc00119c508b60008cdc84470004665421f8002339a107c00118e508360008c688413000462c420780022f8a101c00118ed07ee0008c7a83f3000464841f7800232220f9c00115e107c60008c8083df00046df41e9800235e20edc001191d07260008b56838f000456541c5800234820e1c0011a4d07060008d10836f00045e441b18002311a0d7c0011ab106ae0008da8835300046d241a780022d220d1c0011a95067e0008d188337000466a419988a625720cac3ed0302119c19b80e30459017635686d300ba1b420c9ca2d266d064622691bd2759063e05d80bd18a906367e087731ced062e21c91ec8313509c9d8417d865e1c72002c001000905ee00092c7000905ce10085190c310136354804c828b0a842104143833616020a0c001038e366a099c51122a2187a08fc00127bd03ae0008d430f8e366a06ac001199651bc6a140b7816e033600091368063000401840c78002533a062c00119964fc45a040b9800217446a183ff18f502de0008b41160a0cbc58b40af800236245a483371a3102ae0008b2707f62d02054c0011b120fec6a5409d80024fe48688d268113196c71740478cb2011a02fc79508fe0d2c12484150c420dd419087e1057210b42f240498002) (ReplayFast.packedGroup 6 0x3f047ef8817003e0c4c05d8445059253541a58302803f4cfc0364017803600ec0158017003e006c086803b0056012400b877d08be0cc4038805106560ccc2fd821b056602d4516949f008604f4a299169037a1b5c230868329c20d42038c451089a092a028c03b003600ac024801700e2014416e827304be118c16187a90595014600d803b00560124038805105be092ca17884f010d014600d803b0056005c024807100a20d2404d82d506860b8c41c88af0261026e05e933d10a620e441b88af010e07041c9802480e30cc4107820303ee07ec097933c80a300ec00d802b00920cc408680170efa014417b85fb00e247bc904842120ae414c2a9834c80a30cc43be845f145a026c10d82f504a60ad4a46842100a1026e22f804329b901c62108ea8802f0124086801700e2032c19880c5013600b406c80bf019a12bc8f292172a0e0dda066c223047608b423191bd285d032e00b8049019608b4134823b08b2475c11c846b01d5032e00b810d00e20cec0b64071802e012410481f701161164101820f23ae081c235814d03b5005e024832b002e083c10481f70116083410482b103ee113c101838708d2081c423933c802f012400b83310842015a016c25f011609a200bc049017e043406c8459069e0834a6b8e71002e00b4739401780e24acc00b8030805b08f401682de8057006c01d802b0d36552c086804906624a2c4ff85cb0842111c91180c51f363f0406a803106ce0c6c24282fb115a027c85d937b07290326083804b1de5031e10393f903b500ee00d803b0056006204dc0c708a2092a015d28b021a10e4977837b0749006600d810d0076552c024877b00560d2c055801901be45dc4ff933f23020c9c13782fb047608e413492c3013d014e07690df12b100661a58018805700ec34d85cb0076552c00d80cd021a041c0258ef104ba003c0558ef3053a0a4c14d828b1dfa3bb46eb8eef0e4a014c015850b1df2139caa5801b021a02ac06681070096003c94584390191012e025809b0609032612e8ef11de60a74149829b05161e9477e8eed1bae3bbc40588070e4a014c30a802b09f63bda04dc0e7036100ee00d803b00920434946809b01920d2c2fd816d023e0b34065831b067a08e411680eb829a08da065c27f04e6053c01240c9809203240868107009202fc726804b01d606b41468239088a0c1204dc01b0076032c9468049021a02d406c8a2d22ca1df41ab80f3027e026c0a28762827f012422f877d0c961e6c1de83511d16172c33a8357021a0af42c285b10ea215f40dd8225004e1ee409f8f0500960a3411782c4827f0a1c12f81af0abe016a079c01b021a0364069c0490209032e946810d01960364516916506ae02ac7798fc1023204547ec94371bf1032e08680cb06ae17ec08393c3286e4172065d28d021a0ca402b40c988be1df41ab85cb1d1619d434c816a805700ac47f920c817f04340b04057821a03640b08e768077006c01d8057019209cc01280bf017a0b4c42988cb28fe1d8415340c9821a02aca1380dd0f0e032416e82f9038a130c07382cb044e1a64206822c819303743c894270f3602f406481e905c61a3c2c5833701ce0562064c0c90bfe00da064c337019a117c26183bd0555015e086803b0156012416f825f0496118c50e403b88b209aa010c18b063d006e0078005038e006c00f8005038e4b14002823f2a960bbc22c831104ae113c1c2928d03e6085c06582cf0d324adc3ff87610f8a4a4c448887b25ae07d200dc005001e071c00d80050b961a641678e8b0f8a0c04188802100ae0a8c12b402188be46b40f284a1027d006e00280ab0622006c167913d04ae0da4002823f06021134231842b013e1f64938827d284e0dec153830f070a1d840be401b80361f14002823f01560c44180846326b60a8c177943b04ad006e002823f060202ac188846313fe0bbc06c8385045e095c00d952b03e5006e00280ab08363ae2007c01b01e60014007827d000a0c040d9831107da03248e791ab0312095c2118020801f07fc079801b009200ec069800f050e09a416f83ed08c606449af825106f6097a007c0d3001e08ec05d8174801f034c01b88b1021222bc41c846307f20014163820502ba0644a1780b5043e08b43bd93fb001e08c2069c1b30092001416a82230496113c16b80bb02ba050c0f180d5109a0d2c1af403b8366012400282af05aa092c06983e702ba0d5c20f803b03f50abe3be8049055e0a1c16f83ed08c606441538250855f01241fc82af06920c642f788af10722234745933f0f8a0d0c0ae84d4855f06cc87241ff81e6006c19582e701a60cdc15781ff051a509c17142af80920a1ca13836e83ff118c3be845f055e08540ff42af88c61df417b80b50b3d034e3be845f00920b5413f824b07ce0da406981c108d207fc10a82f5055e52c443087c51d1507fe1b483e708a252bca30814281a7034c10d8273042a07fa173c0cd05ce509c13f42e7867a509c11c42cd84960cf4134423184e20d0416d82c7033506b601280e70381047e16a833d0475031608f80c482db036473a8161817a0e14116415b88e63a42079c01b036600140798049019209f2079c01b01e63a2c2ce87c50d06056c2e38287295a21820adc00501e611640d9835b014a0f842e481791d161f14aa5943f0efa058416e82df05c6)) (q (ReplayFast.packedGroup 6 0x13dc011419f89e6008a0cdc4f1004506562778022832313b4011418989d6008a0bec4e9004505d6269802282df1434011416b8a16008a0b0c5090045057e3a2802282b750bc1694145869205120a8c1312825031608680c4829f184c0a8403f8e1e00fa0a5c49101a5051623b84a4828704b404f413fa56e027a09ec13d0c3a2f4a09ec0e301ca318a040c081004504d605d80bd193504c619e952e825f0cec19f8cc281e749bc00240d3800a007a066c0230aaa3fd2065c4d10045026602481af0092026422c800f0702083caa5825f017a1a3c0d9858b019609a42e4943f01d6016c8a080e7066a42b2065d2fb25b90266024810d00e2092c04c82870156530c0d740a9915a42ec9fc81ae813301241258071080e46ac0bf897f04a20246114800e810f077c0114053896a008a01dc6030cda1802011c02300a6021c6c0868f04e2026489e8d390152188c32b86491756361c04882290075026601180531b0a032c04c8d388197008c0298271092211ec240803b184e096c1b88d868153008c029927504e102660118053098616cc01d910d1b0d021e011808700a704b40294041826a0102029c0530482026442d80cb08aa007c2bd815b007602a415040cb80a609040d1815d001e1164002954b0702069c0d481f1014602f403f8dd31bde02bea4f94a88133014c1208839015e068c0ae951b0d1e0262057c01f0af6003a054c12f1f150266aa581a880a702640299255258a32a204cc09904ca014c054925517da334c75292b9007502a604c93610b8e49349ae8cd300760d1c6684053815e02a41a7836106ca0cac04c8053019a31fc06585b326ba31f2066c0af01520d9416080990d3a034c05d80cd168e169495740d3815e0ffc10b809901520d94029837906c20b04a6a841313be4a549b980d9046639c2065caed18be2f6463f80bb08da038c35385b3062a31f42c292ae815f02a41a7836106ca0cac04c80af00a6032c9628c6e80a70b0435586510d26014a065d2c508a62c746778c0f1a9202ec9c3846d0562038c42d885f10f220dc6ea40af81324d840a540a988a60b0404c80a5083a104c20c803b015231bc05780990d5619449b0869324b6303c6a28d47163a11ac9e240a9813202942098419083a0b040548265015f1ab44ef847514264afc9b991511b9102a6209803b083a026405484c318f902a69ae922b17b23a9463f409988b248540074087a52a09c2011c023252a02a40698087161a11940118b4309061a549378afb01e60cbc9af876107f6200422e8b1c810f02a40118087007602bc065910d013208a4619924d0cc1032e0578087007611340548023285e032c41c88af0262119419b8485080e0fec036924d0a3e303a098c0a900462ffc114924d221a1982057c0870076034c01186ad08f6202c93786d3019a00a2043c44d08c60fbc0578337090a22bc41c942f0046021c06980a924de1b4c04c80cd0052037461940af87de118c0548a1d1a25021e1f78463089a008c19b8485115e20e4a17808700da195c6d0935324de3332043c44d08c60fbc19b8485115e20e4a178023115a225c43f80d3090602bc0ca8da11866192406e809f0f0e367c043857081a7008c2d792c9004502be20381908153284c011c0050682069c054833d001e08a401182d08153066c0988483000a034c057845f068211240d380490b964a2c05486830d3246f40f340d3800a034c0d3413188ca119c0cf9427054104be35481aa823f06141f6856482270cb43a68ada821706d40d281be81e72cdc57d8b430a3a2c32078c20f145e07e2076c0ed08060ff412540ed83f60fe410740eb81aa09540b382be81ab05740af40cd86fa4c6a065c44d08ce4f144b58d1481330264689409b88ce0fbc17e93808133113450886a91b3d021e21a937c80a703641be8e8680770b6c34a92850076357c09682da80a314fc078404182de052a01dc2db007649bc65b403b96560b6c19e80bb008234c4966802302ea12346b68ba5115a4d7485d803b1839010605d833d05b61a5422e913d100235b43b0868d124610cc110403ba7f235aa00fc0490037014c02883110076006c00f827d08ea1ac4020830f0132072408381f3257e03bc9e440418036014c22a82ff0081014e02883110076006c12b84c302160b3a028d10d0077000c00d801f04fa00ec12b845500a20c449bd87d9030e217444d809903e60fcc029403b8006007c13e8ea500760c42029c4cd008101462bc801b803e09f418080ab0036000c22684671fca122411a830b115e071c1888839081e014200dd10d00350106187820d2475007ea13830f003e0c042328041047e003c22680ab071e0794028c22904ae51941674041801e11e4020801f01560c041608043038e4be400186351fb6197c3319427061e02dc2328fc126be075408982ee8087502c0074041801e46ac1e691ac807708a488682cf0b66000a00fc01f08b24e7200fc4732212007c1ad8040803f007c35a84e50f1a006c22a836d0816474c1d3402b8e6244a200fc473284e245c1d58390802f0ea417f84e704ba1d441248e811ce61c94121886f121e48343ad8e71230a39e2007c00f0036005c036943b00da552c13c824504aa007c19e833706260c0c876821b0f8a0854029401f80da552c13c824504aa0f8c1b4844908c61dec24288af0846) (ReplayFast.packedGroup 6 0xcac2178df9031a048408a8fd91de601147ea8195038e3f5c28b8fdc814f37ec70181911bf900ce003810d016e017c0074007821a0cac0198333018a007c1598006806704349378032811f45dc82e403d821a00ce5098ae4805f00cc017810d007a49bc572403d942600ce017810d06560ccc062845f08fe00f2017c10d005e023c0558032811f075c0e681d30032054c3f18093011e0434195824d07ba02dc144845f0efa25d417a401980860062019c1d703a63d840e68f87029200bc086801f0366027c053865d0b8609741ef8fd7015a3f7414c87311f3600cc7f187b904521f92056c1911faa431c7f180331f3644b48769184814f408c2fc90f9005e04340eb80ab1fad00be049808f03ae07340e9810d0cae194404f80f102321b24363815702c600bc0b48e8701ae527c056900129ee1a02017c10d032205cc088802f1d023e3c06b949f0bf202b41ea9022805f044412e810d22360a640178e6d1f063e0406c82c100b100be0ba87a7005e3f7c7d6878b1f3500be0888fa9005e3da43c58f5c805f0524086802f23f6029c0708865291a21bc9088e7282e7064412e8edf1db63bcc77e911b05323bbc77688f9218a47ea0b1c5a50231055e04780f102321b1c364810d0ca2027c32b8093039a055c0b1816982223c120b1cff50ac63a1a0abc10d12963bd47c481111cf2035ca4f80ad0d020874953816882330734078816306564f0c0868651013e195c049808f04ba075c0e99123252a252c06b80a702ae05d408c8fd91ec63fa40a48191005e401414c8f9c823304640be8ef482c73e3408c8ede82af3fdc08c8ef681e3010c50993308087010c18b8156811b04340468337067e3192021c15701e2010c35784812855055e02186af0c9d03c6021832b014a04340ab809f0d5e509c044929509024d74078940d277a1b240d4814e82af194487d414f9c02046c73f414b82963fb40ca8ffa8297069c0e38fe6828b1aac0d0413990de243c0e441358012132a07fd00b1fea06d40be80ff202d013617c804d053d04ae08480f38906003c069825f01e608a488682cb0b66027a084c14f17de12040a2822d025604e44588109026a120c0a58cab039e057466c922b013e14b41148cb8829f0514203822d02562bf409a814e828b05141f783fb1972147c655414582562bf41168135028a2fbc0a7c04d19ad05160368483025608b409c88ad112e120492684a1235632e404f817f24f2052c6554141a6ba03c209cc22d025604d4246840707de01b465c924d089a54745f7413594260542095d2c7045904a62268574824748ac5a6404986ca012408bc12d003501fe1b2804900361ab41b280492316006a039cdf3022e3bb2024d54b00920d6c1b280bd28990126091812906b60d84195804918aa07dc039804117b501ce0fb92a304b101261b2836106b604a4024812301ce01b403f812b026a0d3c0838139065a1aa40dc8585037a01b46eb827b28aa050c0ab8072827304d40918365069e041c1ad80d91c5204a209ac04906b604a403680410255048e024806d02520d6c1a7836106ca0cac17c8c8319ae01fc06c84530176048c61d917f1dd6371a095c22d017e114c04c815d042e058c0cc404982560be409480e706b604ac116804904be113c1b081f7042e0ac405f852b10ee21f443f90b10d9648c416e813384520b2a095c04106b60d9409480d901120d3c083812b1876044c07381bd026a3962095c35b06ca04a406c808901c604cc09586510da604d63d287408267335c05d8e4c82570d94094814301c606f406587410d9e1e9479b412381c6048c10588330cce14d2094c35b069e04d41b2944c824b04940948c2c824b049456f82c5026630f4a178853106e49bc0898139024a2b7c1628337025504e65098c050726310a099d295058904ae5098c04825304b41624125a58e0b1207fd547200103c68d580dd235a473c0a780fe806300c40eb92730d2a00c205ac0b51ff640340c48fec816b02d40d181bf1fcd02d67fc81911fd502a677d8ef703123bd204ec0e5012f032c77b4095817a03942c58125106620d485d883909924e5a046cd0d167a0cd463c4031839646ac1f081cb001e103c2098031012e02d4038801b011a092c143833f08ce02a4242408d801e104c0188097011a02541aa809e812b104c0eb81d1105618643f182b710d6059c0ec408d8062025c1f081cb001e103c20980b5011a027421883b50129027600d833f0586025611482c4811b025c00d833f03a2119c0468139115a22bc85d883927f250bc0f782f927ea025421d809c816b006c10781fb2356081c1c480c68063003c07892f90062081c002801b03ae076c87581bd01ca05cc77c4031801e103c2098005003603c497c81cb03ae07441f0807702be43ac099833f119222b445990bb106e21d41428141006206c40de812b0252117c05a81450095050619f93f9035e023441581ee826709fc01280e51df63bf40a081d50e1a04cc2f440f1801e104c002809f081e006c0eb80f103bf0d5412540f1845206a40ef820f03f21f1c07841df82be0cfc8068fc90f5a1e8c03d41d58bda16dc48e91c48393139c3a340238a0a008a0e3c507004506fe28180228107020c01141bd8b1e008a0ddc501004506d627f8022835718cc01141a98c62008a0d3c4fb0045069627c80228347))) (q (q (ReplayFast.packedGroup 6 0x9cc12f81f700a60e8c07982170596011c7ce4069803e006c01680670116162c01281db046e50bc0828839038622bc07b4067801e09cc02983a30265019600d80571f820d240644007805e006c00b806d003e03b400384291fb2015c1a480c9003601b400f80ed0852120435a91cf281a3bac73b811d1bf1001e017806d0036007c0768007136100be03f80d6805b06bc2c5825e802f00842d492550b5a01fc00b801b0b4205b2010c021002e16842d485ad005a0f84017848d0b5a16a42d08017004200b4032802f003e006c457883901220d4a032c5ad0b52168400b8021005a00bc021c01f00360f840389384805f007c00d858503f609cc012824b007e1a3c05e806102b20acc1a480df01ca09fc23e8043063e1e4c1e481fc805b16b42d4801b0b4200b401780bd04e500be2d485a10b5a00b41c2812b0b5216b400d80bd005b16a42d6801f0042006c2d0802f007e00b40fb808b041100fe111808b04e500b62d485ad003e1684010801b005e00b41fb8056805f16a42d68021002e16842c2803f005e018600f801b00c209cc12581ad0d1e0562030c01f0036018441b812701be473c025406190a622cc0ad825f01ee0712017c5ad0b5200ba029c12b04e500fe00f8071003616140fb820f03f64cf4347884d02b242ec06f91cf018d008600b85ad0b52006c2d0825d0ea200fc01080d9017e003c05583a900a601b40b68e8100ae1e943d5829b05163a147418dc71ce61c8437d80790272091a029c5a90b5a168401f8021001e02ac00d841500ad008603f946d0041010e23e81ea807f0d5c7e98017804216b42d4801b0086001c2d685a90b4200fc010804300a6006c00f94a301b202fc00b40538036080404f82290291010e195839a807f1e742d085ad0b52006c02f806d0f221e3400d805f003e09dc0bc80d51ed900f601e80c480730204705402f803e0412010c5a9001d0046008808900bd004601780210022010c08690eb227d00be00894fb004300e4021802f00be024c00880650042043419585a500ce1e843d38069007e0444029806b020e4f440608e2d1c4e384c71e8e3b00c2154c127812f031604ea029c32b0be2145c1918de91bbe376c1838052807f01a4195803f0be2145c19180b71b8901a608d811500d2008c04785171ca901a608d8de31d7a145c046406780ca019c08d809500ea01a204ac02302de3afa033c065021a053c5098107016e019a047c11b0046069475d408d832a3b1203ac11b038e3af2034cecd023638e2033cddf037e379201cc10d008643ac017805f01260044032832b00ce2b9401c80750129019e937805e80cb043403290eb00cd019601e80650b4a0cac08682f7011e24aa033c10d0656148c8f5806700720bdc032c5a5225900e6086832b15ca53a419185a50072063c014402180ca00440178069004201ae0358115011900860108069005e02564a080b4811b0cac72d806b034a046c72b402180d20194008805f0126010c195808d022202dc191802914ee0acc010408d805e02a2035c32b1cb600fc0888de10312377a034c05f068a1b3a032c0f100bd00fe6e68dcf0312374201cc33f067604bc041809519890046021810d007e10dc086803f008645dc01f810d005e00e4008803f00860434017803922ca041c195809323020acc03584210efe03d201cc039284900fe02f8093005e010c08680ad006200e40508a2d0b4a03440328067007e3cfc78b8f2d1dd206f4059403f80d202340328067021a03847738f37031217d4798809f028a00fa070c19b037a3b947898f2b0167099c1d78c74811b02340598f4103363cea059c16103463cda046cf3f1e72067c7a24053811a014c684833f18c102b6059805f012600bc021810d065602b451685a5057902b605b811506560674056832b0579034650980b6815b04342d280d9015a3804060cdfd031237ea05bc13d067e12fa059c05f005e04346eb81210166169451680b70182008c0d2816f1e5e449c79a40c19e66071c0ca8f45224e3ce205bc521008a1b7489080b71e8a069c79c40b7834a05bc79d40b39e7e008c0d2816f1e623cdc2888f40815b0acc2b18281145a10e49c140938656531c049805f0656010c052803122e602b2049c32b08e2442202fc00f06560e6c00cc02f0086043400f8019016e0dbc190805f02aa03840b382b7001e0704086827f032e105406080d103c2027c049938710b620e40ad80b304e5038602f81550086043400f801906420dbc05b802f066e000418281670556003c0cb8415018203440ee81e1013e05fc049937910b620e4a1780b306c5017e007801906421054021810d005e065c19580b700be000422f877d015608ac77981110251017e086827f0382038c007845f0efa065c20a80ab04563bca00cc10d003e038402f801881c30414062402f805e196c32c810d0ca6038404f80430292007c08c824b050e0b34128833f04b6083c2e982de823300bc32d8659021a194c070809f0086052408c833f0b6607e4092938b1d4a0ae20a4c10d003e0dbc08c83370b660aaa08cc5b3056d0386017832b0cb6035e1cd800e805f00bc19592bc814f40140e38fe88067052c053402f806600bc0218a13021a041ca5040ad821a02b42d280d9020e4172056c10d277a3b8c15e403380660434003802f015602b420a800e815b) (ReplayFast.packedGroup 6 0x8e0168023006e4162011c02d006e008c70e404582de418a020c6510001006e00d874124aa00a40618042807700ec56d802f2592006a01dc01b0076010459c403b8036284c5878047165a11a4022806d0076000c4e08122807711340238b2d008a01b401d811f1699011e00d804500da46b45098b0f221a011c0a18b39007611944e08b4c807700ec1148b2c808f01241e18e308077006c8d687d714262c3c0c2803b11e6227c07d913d163d00ee00d86ad042200ec5a5404580361a5435781408087045c57c804300060114580804715720c348868af70302130c567828f15e9011e132801a808b48ac00d40438086045c57c404380862bd400d845d008a1d5c57b404580862bd4185828f159d010e02180451571010e31a83fb00862bdc3ec818500c5011600d804315ee0d1c4da8b00808716cc1148b00807f115c14b80a4805f00bc01aca13000100be02d81ed000a00040838017005e0114367809f013a016c0028045013e1a9c00080170d9e00bc0f681070b4a1614023846700a2346c22680e3066e00d418a934b07c202ec03b808319ae320c1ab803f008501462c280010b4a016c0178005008a027c02386ad00a202f4a17884d21764dec67f86eb24de00a2028c4670d4e16140718337017a0c52023c1ed00a10116017805b03da00042d28585221a011402380519a1612fc6c5868f02ca49bc662404788ce011c02884d719fd014607183370705011e6b88d1b089a038c19b809b056249bc66b40458002443401785a50d5201149fc90bb115a011c24c883b19f9011e017804500021ab407285850a7e12e43ef87db27f2217c40d86a9291e1e1c40584390d2a0982022c001221a016c2d280451a1233ec2358371029a33b2022c0e50d52016c00085a50b0a11b4022926f00a605c418a404580021ab42c280510abe1e1c3ef880b08721a54032402f80b6001400086ad0b4a01143c3880b100a1bac21c8461008e49bc02d80010b4a00142c28057005e2c44397868f0a7e423442988cb0d2a491a02bc75923620b62017c05b0002001400b85850d2a1e6c40080db0ec21f7c28e809f15fe2bdc0c380cb01de00ba023cb4b16722c3c5968b75089a42ec456926f02a2011a022c05b03da001400081070d5a169400b805f221a1bac367809f00ae2d2c022809680af49bc2c2800500ae00a202fc585000a00042d2805b00be018406c805700523a12032c79b01b50186937800080bf2d2c59c8b0f165a2dd42268e6880b704b400040578e5e030c0288afe808b2d2c0778b0e800b16bc002403f885e005c8968045073e0ab2017c53f25e1003e01f9085005e38fa000c00f00be000202ac1a5034606246fb8fcb238a3f0a029c13100a9013682f9065031241b2025d0832066423c7a380592091010e6ee8f1d032a3c7a01fc0c1034a008c83e402f832a4242016c03f20c100960848cc2804337ec0da8e02803f06ec7f6401d9c163fd40ca90008033029c6ff40079fea402c027894b202e05ac705400180d2043400c800101560184012802f000e00b402b82c10086014a00cc10d0156009400c800100c2509c24688af107250bc0264001804a001400d8019015601842268065003a22bc242940b0001007603080050036007c05580650042009400c804b00ae161402d81bd10725194033821f0ef60072033c839004a006c00c801f00c20dfc114835c80b709a402d80e7044e1e1c03d405780c2006c00f80ab004a0064025805704d2016c05d80e7103a151202bc025003600640558061091a018400d801f0156009400c804b115a22bc45990bb107220dc9fc946500ae08a410f4057804a006c00c806101760dfc09391cd0609012e0e1823700ae06ba010c065004a0014a058025003600640558061089a0004083804b090a3bcc77888ad082a00c485d8dd7018e020c0108ef9021e0bac17482e106d6040403940658f2a1fbc11482bb00f627fc04292cf0c1a0ee401086150e1a04dc32e80b480c344341528005003e077a012c061284e001400d80d300c20094032828700ce1fbc15440678b6608a40924065803602e449288ad21764fe43f7809f288a06da012c27904fe092c01282fb0549009631a81831116211485d94810049018605c80d300c208a40758179235a46ac1e88f6080c3034c030827900ca092a030c0d300c2019c04c8069800a006a033c0d300c201960ae80050452006c0bc804b2969018603682550d36001411485cb00360afc1d183128077032c0d5803a80bf01241cd40578a8a0dfc457404787de121201fce1f032a416a01bc1a50312386a017c0170b6100b68bc81bd05f1001e00d803f017a005c00f815b109a214c85d883700ae001c12581af005a4fe409391cd050d001e00b8007007e015c00d80bd005e162c7e38e7d06ae0362017c017007e001c02b804700da006c0ad8839115e009401b81e9082a02ac01740478036007c34780bd03660574023858b298a009202bc01f003602f402f806d01320574023858b004a162c19e8337046e04140e140479ec602bc73e403f8036007c033825e805f503c02b4007805e006c003805f002e007c034804700d607ec01f80bd00ca0182035c01f005e001c00d8069008e02ac00b804280cb0d247e340438036017c02180bd20aa3acc03280d9145a0bac17682e9069245d48e74047802e)) (q (ReplayFast.packedGroup 5 0x43d687a7000a015c01e8021032600c400a85fd05ee062c3a9802b0e21004600780250022007a001c07100320004aa387ad0006024c011400f804a06a403880190002551c3d3800500ae00ec002800f210a02840c98308804b00940d480710002551c007801900ae001400087ad0f4e0a64009806101b1004e17b8012804b4a3412e81a900e2006400095470f5a1e843d3800500ae008414c8291005a036401280bd06ea3aac7678ed100523a7a016c00100420a4414c825d035201c400c95470f5a1e843d3874300ae0b0417b8551009a012c0168ff5212240d402c904a805b3d240488f1700531d540658726804301c40009547001d007e03880190002551c3d6804c803b3f1402a8fc8800301c404280008007025491f4001816a006400180570002252a001c01900ae0014016800310b200040744003803200140388003003a027c0248093008900760d4801d000606a400f801900ae00849468035005e300c615896b187500860178bdc803f020c0af8e38800701c400c8005000600bc56e81a9003b032c8484019800e014a00ac7352aa61d4c1a485fc802703e4021400d9c661eb472d4007803e017c0338041000e01ec891801500321b9c009806b00a2015c9104007803a12cc02f806700ea001c02f800c803b017c00e801f8082017c033801f00d6014402b809705e20084405843910021e9c0664021803e05ec017831700c2015c0898028803f010402f806700ea025c07f401980be010405295470032007c010403780ba019c0328073014600dc019806500d2021201bc03700d2019403180770f42021c3758274803f00640b5801e80bb017403585d90bbe018c2ae808d011e4c72039c00500e5003602b804100ce0032052c04100ce01ec89186dd0269005689184dd002a1ba204bc5251295011e023813e808b011404b40a1a126421c0c4909e813b131c0194045813a0694022409d9c3a068c710400d898a131c37086df001a170403580510016488204dc5db0bc501ce029805d80ce0194039805c813316ec330408f8016023a04bd0691c3e069c830402581f20bdc0124095883a00c2038c0710082022a013c02704c60d62048cf4510d63ce2047d2d50d0100064da8000811b474400040898112000202ec05d0001022e3278000810f1ca400040858d9e000203fd35d000100a6014800080f74ccc0004079a592000203bc91b000101d694a800080e71b3400040718d560002035c6c7000101a6324800080cf195c00040658caa0002031c6910001017e32d800080b71abc00040578b4a0002029c6d3000101463648000808f1a5400040378d5a0002016c537010d) (q (ReplayFast.packedGroup 4 0x1e7406e80028003051c028800300b6005c0048681001e0034000800b000e1ec4002873b042603f418e860901361c7a002c017028e002400687b100de0004028800300b61a0402b800505ca4ec404e85d90065003e00080170016001c001805b00ae01b400280a300210036000801700a2000c02d86810016001c02b806d000a1e843d3800f001a004601b866122ae4be439d8427276205dc085400d8002002c02d874b0e9e00341b9875f05061e22005c5bd0015003602d80010019003e02d800101460b943a5874f001b1cec0138609001716e43304009800600148e780b110b1001e2df8098800700d4017800500ae000c01d800100da2b440038ad708ca01840218c4f00f9001e00280570006006c01d4003800600bc0248057002e00040028007014609b401f81131d0d001e00b800100ae00e40364003802e000402b806d0102382c002800100ae005c1368e87000e000402b806d000612fc0888fd30002001400b80a300ae1eac10c829506ae542c05e8108800f00140674003880e12fa000c089000e0064002807100021e9c023801900021eb43d38057000a000c8968521001206a400940098032000402b80032372002c002804f00fe00240818521238a16140d4800c800701c400c80012a8e1eb402b801d0022003c00180250032) (ReplayFast.packedGroup 0 0x3c80031cde0004001805b0115000600191cf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30297 : (runProg 6 (evenMask 217) (s30297,get4 s30297 0) p30297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h62 h64 h80 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s30297 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u1 Z7 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z4331,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u60 Z1429 60),Z5226,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2213,(R (R Z6786 u16 16) u80 80),Z2213,Z2213⟩⟩,⟨⟨Z159,Z3540,Z7748,Z159⟩,⟨Z1008,Z4556,Z1008,Z1008⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5377,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6940 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z347,Z3758,Z347,Z347⟩,⟨Z1149,Z4806,Z1149,Z1149⟩,⟨Z1831,Z5525,Z1831,Z1831⟩,⟨(R u49 Z2526 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z518,Z4075,Z518,Z518⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨Z2002,Z5708,Z2002,Z2002⟩,⟨(R u126 Z2777 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u65 Z31 65)⟩,⟨Z920,Z4376,Z920,Z920⟩,⟨(R Z1461 u124 124),(R Z5250 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2240,Z6823,Z2240,Z2240⟩⟩,⟨⟨Z190,Z3589,(R (R Z7829 u64 64) u128 128),Z190⟩,⟨Z1035,(R Z4623 u103 103),Z1035,Z1035⟩,⟨Z1659,Z5425,Z1659,Z1659⟩,⟨(R u45 Z2384 45),Z6966,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1196,(R Z4830 u103 103),Z1196,Z1196⟩,⟨Z1856,Z5554,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7110,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z554,Z4190,Z554,Z554⟩,⟨Z1354,Z4986,Z1354,Z1354⟩,⟨(R u120 Z2068 120),Z5754,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2872 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3424,Z7567,(R u65 Z66 65)⟩,⟨Z957,Z4426,Z957,Z957⟩,⟨(R u93 Z1490 93),Z5280,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z6869,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u14 Z264 14),Z3642,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1095,Z4741,Z1095,Z1095⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),Z6996,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z402,Z3992,Z402,Z402⟩,⟨(R Z1224 u56 56),Z4854,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z1905 109),Z5602,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z7146,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z581,(R Z4224 u103 103),Z581,Z581⟩,⟨Z1389,Z5023,Z1389,Z1389⟩,⟨Z2133,(R Z5823 u103 103),Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7653,(R u1 Z104 1)⟩,⟨Z991,Z4495,Z991,Z991⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨(R Z2292 u124 124),(R (R Z6902 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z303,Z3708,Z303,Z303⟩,⟨Z1124,Z4778,Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R Z5482 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z7055,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z475,Z4015,Z475,Z475⟩,⟨(R u120 Z1245 120),Z4923,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1962,Z5654,Z1962,Z1962⟩,⟨Z2734,(R (R Z7191 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z617 u80 80),Z4280,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1413,Z5202,Z1413,Z1413⟩,⟨Z2178,Z6739,Z2178,Z2178⟩,⟨(R u127 Z3043 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7466 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1433 60),Z5230,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2219,(R (R Z6791 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z165,Z3555,(R (R Z7767 u64 64) u128 128),Z165⟩,⟨Z1018,Z4571,Z1018,Z1018⟩,⟨(R (R Z1629 u16 16) u64 64),Z5385,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6947,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3762,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1160,Z4814,Z1160,Z1160⟩,⟨Z1835,Z5533,Z1835,Z1835⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z534,Z4083,Z534,Z534⟩,⟨Z1329,Z4967,Z1329,Z1329⟩,⟨Z2032,Z5712,Z2032,Z2032⟩,⟨Z2806,(R (R Z7297 u16 16) u80 80),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z7496,(R u1 Z37 1)⟩,⟨Z925,Z4383,Z925,Z925⟩,⟨(R Z1465 u124 124),Z5259,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2245 60),Z6842,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1039,(R Z4631 u103 103),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),Z6971,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1200,Z4838,Z1200,Z1200⟩,⟨Z1861,Z5566,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z559,Z4198,Z559,Z559⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨(R u120 Z2073 120),(R Z5763 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2879 120),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z7613,(R u65 Z70 65)⟩,⟨Z967,Z4443,Z967,Z967⟩,⟨(R u29 Z1501 29),Z5292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2269,(R (R Z6877 u64 64) u128 128),Z2269,Z2269⟩⟩,⟨⟨Z277,Z3674,Z277,Z277⟩,⟨Z1102,Z4745,Z1102,Z1102⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨Z2472,Z7009,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1231 120),Z4863,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R u120 Z2660 120),Z7154,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z593,Z4232,Z593,Z593⟩,⟨Z1394,(R Z5031 u103 103),Z1394,Z1394⟩,⟨Z2154,Z6719,Z2154,Z2154⟩,⟨(R Z2971 u62 62),(R (R Z7427 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7667,(R u65 Z118 65)⟩,⟨Z995,Z4518,Z995,Z995⟩,⟨(R u29 Z1564 29),Z5335,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2298 45),Z6908,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z314,Z3716,Z314,Z314⟩,⟨Z1133,Z4786,Z1133,Z1133⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z7061,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,⟨(R u29 Z1255 29),(R Z4929 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7197 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4295,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u60 Z1417 60),Z5210,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2184,Z6744,Z2184,Z2184⟩,⟨(R u60 Z3060 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4344,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1444,Z5238,Z1444,Z1444⟩,⟨Z2225,(R (R Z6805 u64 64) u128 128),Z2225,Z2225⟩⟩,⟨⟨Z178,Z3568,(R (R Z7781 u64 64) u128 128),Z178⟩,⟨Z1025,(R Z4592 u103 103),Z1025,Z1025⟩,⟨Z1637,Z5398,Z1637,Z1637⟩,⟨(R u109 Z2356 109),Z6954,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z356,Z3794,Z356,Z356⟩,⟨Z1172,(R Z4818 u103 103),Z1172,Z1172⟩,⟨Z1847,Z5537,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z7096,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z543,(R Z4091 u103 103),Z543,Z543⟩,⟨Z1336,(R Z4971 u103 103),Z1336,Z1336⟩,⟨Z2039,Z5720,Z2039,Z2039⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7304 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R (R Z7511 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z930,(R Z4391 u103 103),Z930,Z930⟩,⟨(R u29 Z1473 29),Z5263,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),(R (R Z6855 u64 64) u128 128),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z4656,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6981 u64 64) u128 128),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z383,Z3954,Z383,Z383⟩,⟨Z1204,Z4842,Z1204,Z1204⟩,⟨Z1865,Z5588,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z7129,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z563,Z4208,Z563,Z563⟩,⟨Z1370,Z5005,Z1370,Z1370⟩,⟨(R Z2078 u103 103),(R Z5789 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7415 u16 16) u80 80),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R (R Z7629 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z980,Z4452,Z980,Z980⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5315,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2275,Z6888,Z2275,Z2275⟩⟩,⟨⟨Z289,Z3680,Z289,Z289⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨Z1770,Z5466,Z1770,Z1770⟩,⟨(R (R Z2485 u80 80) u128 128),Z7018,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u120 Z1237 120),Z4871,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1940,Z5619,Z1940,Z1940⟩,⟨(R u120 Z2673 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z605,Z4256,Z605,Z605⟩,⟨Z1402,Z5193,Z1402,Z1402⟩,⟨Z2159,Z6724,Z2159,Z2159⟩,⟨(R u126 Z2990 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z7691,(R u65 Z128 65)⟩,⟨Z999,Z4527,Z999,Z999⟩,⟨(R u93 Z1581 93),Z5343,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2306 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z323,Z3722,Z323,Z323⟩,⟨Z1139,Z4794,Z1139,Z1139⟩,⟨Z1823,Z5512,Z1823,Z1823⟩,⟨(R u113 Z2516 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z500,Z4030,Z500,Z500⟩,⟨(R u93 Z1287 93),Z4939,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R Z5672 u103 103),Z1976,Z1976⟩,⟨(R u126 Z2768 126),Z7212,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4318,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1421,(R Z5214 u103 103),Z1421,Z1421⟩,⟨Z2188,(R (R Z6764 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3072 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R (R Z7479 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z905,Z4350,Z905,Z905⟩,⟨Z1451,Z5242,Z1451,Z1451⟩,⟨Z2236,Z6818,Z2236,Z2236⟩⟩,⟨⟨Z186,Z3574,(R (R Z7811 u64 64) u128 128),Z186⟩,⟨Z1031,Z4600,Z1031,Z1031⟩,⟨(R (R Z1655 u80 80) u128 128),Z5420,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6960,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z363,Z3817,Z363,Z363⟩,⟨Z1186,Z4826,Z1186,Z1186⟩,⟨Z1851,Z5546,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z7102,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,⟨Z1348,Z4979,Z1348,Z1348⟩,⟨Z2048,Z5732,Z2048,Z2048⟩,⟨(R u127 Z2831 127),(R (R Z7399 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R (R Z7556 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z934,Z4402,Z934,Z934⟩,⟨(R u93 Z1484 93),Z5272,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2254 60),Z6863,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u14 Z256 14),Z3620,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1082 93),Z4736,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z5445,Z1736,Z1736⟩,⟨Z2446,(R (R Z6991 u64 64) u128 128),Z2446,Z2446⟩⟩,⟨⟨Z392,Z3986,Z392,Z392⟩,⟨Z1212,Z4850,Z1212,Z1212⟩,⟨Z1869,Z5598,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z7138,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z569,Z4219,Z569,Z569⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z5797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7643,(R u1 Z100 1)⟩,⟨Z986,Z4480,Z986,Z986⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5322,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2283,Z6893,Z2283,Z2283⟩⟩,⟨⟨(R Z297 u78 78),Z3688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1119,Z4774,Z1119,Z1119⟩,⟨Z1799,Z5474,Z1799,Z1799⟩,⟨(R u49 Z2495 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4010,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1241,Z4883,Z1241,Z1241⟩,⟨Z1948,(R Z5627 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z7182,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4266,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,Z5198,Z1408,Z1408⟩,⟨Z2164,Z6734,Z2164,Z2164⟩,⟨(R u60 Z3009 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z146,Z3528,Z7735,Z146⟩,⟨Z1003,Z4534,Z1003,Z1003⟩,⟨(R u93 Z1591 93),Z5366,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2315 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z332,Z3738,Z332,Z332⟩,⟨Z1145,Z4802,Z1145,Z1145⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R u113 Z2521 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4062,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨(R u120 Z2773 120),Z7238,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z767,Z4325,Z767,Z767⟩,⟨Z1425,Z5222,Z1425,Z1425⟩,⟨Z2209,(R (R Z6782 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u126 Z3202 126),(R (R Z7454 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7461 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4332,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1430,(R Z5227 u103 103),Z1430,Z1430⟩,⟨Z2214,(R (R Z6787 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z160,Z3542,Z7749,Z160⟩,⟨Z1009,(R Z4560 u103 103),Z1009,Z1009⟩,⟨Z1606,(R Z5382 u103 103),Z1606,Z1606⟩,⟨Z2329,(R (R Z6941 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z348 u103 103),Z3759,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1151,Z4807,Z1151,Z1151⟩,⟨Z1832,Z5526,Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨Z2003,(R Z5709 u103 103),Z2003,Z2003⟩,⟨(R u126 Z2778 126),(R (R Z7294 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨Z921,Z4378,Z921,Z921⟩,⟨(R Z1462 u124 124),Z5251,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,(R (R Z6828 u64 64) u128 128),Z2242,Z2242⟩⟩,⟨⟨Z192,Z3591,(R (R Z7845 u64 64) u128 128),Z192⟩,⟨Z1036,(R Z4624 u103 103),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z6967,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3854,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1197,Z4831,Z1197,Z1197⟩,⟨Z1857,(R Z5559 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z7111,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z555,Z4192,Z555,Z555⟩,⟨Z1355,Z4991,Z1355,Z1355⟩,⟨Z2069,Z5755,Z2069,Z2069⟩,⟨(R u120 Z2873 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,Z7607,(R u65 Z67 65)⟩,⟨Z958,Z4428,Z958,Z958⟩,⟨(R u93 Z1493 93),(R Z5285 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z6870,Z2260,Z2260⟩⟩,⟨⟨(R u14 Z267 14),Z3644,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1096,Z4742,Z1096,Z1096⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z3994,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1228,Z4859,Z1228,Z1228⟩,⟨(R u109 Z1906 109),Z5603,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z7151 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z588 u16 16),Z4227,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,Z5024,Z1390,Z1390⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨(R Z2942 u125 125),(R (R Z7424 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7654,(R u65 Z115 65)⟩,⟨Z992,Z4496,Z992,Z992⟩,⟨(R u29 Z1554 29),(R Z5332 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z6903,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z308,Z3710,Z308,Z308⟩,⟨Z1125,Z4779,Z1125,Z1125⟩,⟨Z1815,(R Z5483 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z7057,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4016,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u120 Z1246 120),Z4924,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1963,(R Z5655 u103 103),Z1963,Z1963⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7194 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4282 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1414,Z5203,Z1414,Z1414⟩,⟨Z2180,Z6741,Z2180,Z2180⟩,⟨(R u127 Z3044 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4339 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1440,Z5235,Z1440,Z1440⟩,⟨Z2220,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z2220,Z2220⟩⟩,⟨⟨Z173,Z3563,(R (R Z7775 u64 64) u128 128),Z173⟩,⟨Z1020,Z4572,Z1020,Z1020⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5390 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6949,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨Z1837,(R Z5534 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7090,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z536,Z4084,Z536,Z536⟩,⟨Z1330,Z4968,Z1330,Z1330⟩,⟨Z2034,(R Z5717 u103 103),Z2034,Z2034⟩,⟨(R Z2810 u56 56),(R (R Z7298 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R (R Z7500 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z926,Z4387,Z926,Z926⟩,⟨(R u29 Z1468 29),(R Z5260 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,(R (R Z6847 u64 64) u128 128),Z2246,Z2246⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,(R Z4632 u103 103),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6975,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1201,Z4839,Z1201,Z1201⟩,⟨Z1862,Z5567,Z1862,Z1862⟩,⟨(R u49 Z2589 49),Z7119,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z560,Z4200,Z560,Z560⟩,⟨Z1362,Z5002,Z1362,Z1362⟩,⟨Z2074,Z5768,Z2074,Z2074⟩,⟨(R u120 Z2882 120),(R (R Z7411 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R (R Z7617 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z969,Z4447,Z969,Z969⟩,⟨(R u29 Z1502 29),Z5293,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2270,(R (R Z6880 u64 64) u128 128),Z2270,Z2270⟩⟩,⟨⟨Z283,Z3675,Z283,Z283⟩,⟨Z1107,Z4746,Z1107,Z1107⟩,⟨Z1762,Z5459,Z1762,Z1762⟩,⟨(R Z2482 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z4000,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u120 Z1234 120),(R Z4868 u103 103),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R u120 Z2661 120),Z7158,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨Z1395,Z5036,Z1395,Z1395⟩,⟨Z2156,Z6720,Z2156,Z2156⟩,⟨(R u126 Z2978 126),(R (R Z7428 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,Z7668,(R u65 Z125 65)⟩,⟨Z996,Z4520,Z996,Z996⟩,⟨(R u29 Z1565 29),Z5340,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2299 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z315,Z3718,Z315,Z315⟩,⟨Z1135,Z4788,Z1135,Z1135⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R u113 Z2513 113),Z7062,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z483,Z4022,Z483,Z483⟩,⟨Z1278,Z4930,Z1278,Z1278⟩,⟨Z1973,(R Z5664 u103 103),Z1973,Z1973⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7199 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4296,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1418,Z5211,Z1418,Z1418⟩,⟨Z2185,Z6748,Z2185,Z2185⟩,⟨(R u60 Z3061 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R (R Z7474 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4346,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1445,(R Z5239 u103 103),Z1445,Z1445⟩,⟨Z2231,Z6811,Z2231,Z2231⟩⟩,⟨⟨Z181,Z3569,(R (R Z7790 u64 64) u128 128),Z181⟩,⟨Z1026,Z4595,Z1026,Z1026⟩,⟨Z1643,Z5403,Z1643,Z1643⟩,⟨(R u109 Z2357 109),Z6955,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z357,Z3799,Z357,Z357⟩,⟨Z1177,Z4819,Z1177,Z1177⟩,⟨Z1848,Z5542,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z7098,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z544,(R Z4092 u103 103),Z544,Z544⟩,⟨Z1337,Z4972,Z1337,Z1337⟩,⟨Z2041,(R Z5725 u103 103),Z2041,Z2041⟩,⟨(R u120 Z2820 120),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,Z7547,(R u1 Z43 1)⟩,⟨Z931,(R Z4392 u103 103),Z931,Z931⟩,⟨(R u29 Z1474 29),Z5268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,Z6856,Z2251,Z2251⟩⟩,⟨⟨(R Z244 u77 77),Z3617,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1070 93),Z4675,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z6984,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z385,Z3975,Z385,Z385⟩,⟨Z1206,Z4843,Z1206,Z1206⟩,⟨Z1866,Z5589,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7130,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z565,Z4211,Z565,Z565⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨(R u45 Z2084 45),(R Z5790 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7416 u16 16) u80 80),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7633,(R u1 Z91 1)⟩,⟨Z983,Z4470,Z983,Z983⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5316,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2277,Z6889,Z2277,Z2277⟩⟩,⟨⟨Z292,Z3682,Z292,Z292⟩,⟨Z1116,Z4771,Z1116,Z1116⟩,⟨Z1774,Z5467,Z1774,Z1774⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z455 u77 77),Z4007,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1238,(R Z4876 u103 103),Z1238,Z1238⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨(R Z2678 u124 124),Z7175,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z606,Z4258,Z606,Z606⟩,⟨Z1404,Z5194,Z1404,Z1404⟩,⟨Z2160,(R (R Z6730 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u126 Z2991 126),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,Z7699,(R u65 Z129 65)⟩,⟨Z1000,Z4528,Z1000,Z1000⟩,⟨(R u93 Z1582 93),Z5347,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6933 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z328,Z3724,Z328,Z328⟩,⟨Z1142,Z4799,Z1142,Z1142⟩,⟨Z1824,(R Z5513 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2517 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z501,Z4031,Z501,Z501⟩,⟨(R u93 Z1292 93),Z4941,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,Z5673,Z1983,Z1983⟩,⟨(R u126 Z2769 126),Z7216,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4320,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u60 Z1422 60),Z5215,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,(R (R Z6779 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u65 Z28 65)⟩,⟨Z906,Z4351,Z906,Z906⟩,⟨Z1453,Z5247,Z1453,Z1453⟩,⟨Z2237,Z6819,Z2237,Z2237⟩⟩,⟨⟨Z187,Z3575,(R (R Z7814 u64 64) u128 128),Z187⟩,⟨Z1032,Z4602,Z1032,Z1032⟩,⟨(R (R Z1656 u80 80) u128 128),Z5422,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6962,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z365,Z3823,Z365,Z365⟩,⟨Z1190,Z4827,Z1190,Z1190⟩,⟨Z1853,(R Z5551 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨(R Z2053 u56 56),Z5733,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2867 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,Z7557,(R u65 Z63 65)⟩,⟨Z936,Z4403,Z936,Z936⟩,⟨(R u93 Z1485 93),(R Z5277 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2255,Z6864,Z2255,Z2255⟩⟩,⟨⟨(R u14 Z261 14),Z3632,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1083 93),Z4737,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R Z5446 u103 103),Z1749,Z1749⟩,⟨(R Z2456 u64 64),Z6992,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z395,Z3988,Z395,Z395⟩,⟨Z1213,(R Z4851 u103 103),Z1213,Z1213⟩,⟨Z1870,Z5599,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7139,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z573,Z4220,Z573,Z573⟩,⟨Z1384,Z5015,Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z5802,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7645,(R u1 Z101 1)⟩,⟨Z988,(R Z4483 u103 103),Z988,Z988⟩,⟨(R u93 Z1531 93),Z5328,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2286,Z6894,Z2286,Z2286⟩⟩,⟨⟨(R Z298 u78 78),Z3689,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1120,Z4775,Z1120,Z1120⟩,⟨Z1800,Z5475,Z1800,Z1800⟩,⟨(R u49 Z2502 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u14 Z470 14),Z4011,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u120 Z1242 120),Z4884,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1949,Z5633,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4268,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1409,Z5199,Z1409,Z1409⟩,⟨Z2165,Z6735,Z2165,Z2165⟩,⟨(R u127 Z3037 127),(R (R Z7437 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z147,Z3531,Z7738,Z147⟩,⟨Z1004,Z4535,Z1004,Z1004⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5368,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2318 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨Z1146,Z4803,Z1146,Z1146⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u49 Z2523 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4070,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,Z4953,Z1309,Z1309⟩,⟨Z1998,Z5687,Z1998,Z1998⟩,⟨(R u126 (R u120 Z2774 120) 126),Z7241,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z768,Z4326,Z768,Z768⟩,⟨(R u60 Z1426 60),Z5223,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,(R (R Z6783 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7455 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7462 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z776 u77 77),Z4334,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u60 Z1431 60),Z5228,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2215,(R (R Z6789 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z163,Z3543,(R (R Z7753 u64 64) u128 128),Z163⟩,⟨Z1015,Z4564,Z1015,Z1015⟩,⟨(R Z1627 u16 16),Z5383,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2330 45),(R (R Z6942 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3760,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1154,Z4808,Z1154,Z1154⟩,⟨Z1833,Z5527,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,⟨Z1327,Z4961,Z1327,Z1327⟩,⟨Z2030,Z5710,Z2030,Z2030⟩,⟨(R u126 Z2780 126),(R (R Z7295 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7489,(R u65 Z34 65)⟩,⟨Z922,Z4379,Z922,Z922⟩,⟨(R Z1463 u124 124),Z5253,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2243,Z6839,Z2243,Z2243⟩⟩,⟨⟨Z193,Z3593,Z193,Z193⟩,⟨Z1037,(R Z4627 u103 103),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z6969,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3860,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1198,Z4832,Z1198,Z1198⟩,⟨Z1859,(R Z5560 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7112,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨Z1356,Z4992,Z1356,Z1356⟩,⟨(R u120 Z2070 120),Z5756,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2876 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7608,(R u65 Z68 65)⟩,⟨Z959,Z4436,Z959,Z959⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5286 u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2261 60),(R (R Z6873 u64 64) u128 128),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z270,Z3656,Z270,Z270⟩,⟨Z1098,(R Z4743 u103 103),Z1098,Z1098⟩,⟨Z1759,(R Z5456 u103 103),Z1759,Z1759⟩,⟨(R (R Z2461 u16 16) u64 64),Z7002,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z3995,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,(R Z4860 u103 103),Z1229,Z1229⟩,⟨(R u109 Z1917 109),Z5608,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2648 60),Z7152,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4228,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1391,(R Z5029 u103 103),Z1391,Z1391⟩,⟨Z2145,Z6713,Z2145,Z2145⟩,⟨Z2946,(R (R Z7425 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R (R Z7659 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z993,Z4515,Z993,Z993⟩,⟨(R u29 Z1555 29),Z5333,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z6905,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z309,Z3713,Z309,Z309⟩,⟨Z1127,Z4784,Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),Z7059,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4018 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u120 Z1247 120),Z4926,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨(R Z2757 u56 56),(R (R Z7195 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4284 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1415,Z5208,Z1415,Z1415⟩,⟨Z2182,Z6742,Z2182,Z2182⟩,⟨(R Z3049 u124 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7468 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1441,Z5236,Z1441,Z1441⟩,⟨Z2222,Z6795,Z2222,Z2222⟩⟩,⟨⟨Z174,Z3564,Z7776,Z174⟩,⟨Z1022,(R Z4589 u103 103),Z1022,Z1022⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5391 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6950,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1169,Z4816,Z1169,Z1169⟩,⟨Z1838,Z5535,Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z539,Z4087,Z539,Z539⟩,⟨Z1333,Z4969,Z1333,Z1333⟩,⟨Z2035,Z5718,Z2035,Z2035⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7299 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7501,(R u1 Z39 1)⟩,⟨Z927,Z4388,Z927,Z927⟩,⟨(R u29 Z1469 29),Z5261,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2248 60),Z6849,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1041,Z4651,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6976,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨Z1202,Z4840,Z1202,Z1202⟩,⟨Z1863,Z5572,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z7121,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z561,Z4203,Z561,Z561⟩,⟨Z1363,Z5003,Z1363,Z1363⟩,⟨(R u120 Z2075 120),Z5769,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2885 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7618,Z88⟩,⟨Z970,Z4450,Z970,Z970⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5298,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2272,(R (R Z6886 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z285,Z3677,Z285,Z285⟩,⟨Z1108,Z4768,Z1108,Z1108⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R Z2483 u80 80),Z7016,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z4869,Z1235,Z1235⟩,⟨Z1936,(R Z5617 u103 103),Z1936,Z1936⟩,⟨(R u120 Z2666 120),(R (R Z7166 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z600,Z4236,Z600,Z600⟩,⟨Z1396,Z5037,Z1396,Z1396⟩,⟨Z2157,Z6721,Z2157,Z2157⟩,⟨(R u126 Z2979 126),(R (R Z7429 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R (R Z7672 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z997,(R Z4523 u103 103),Z997,Z997⟩,⟨(R u29 Z1567 29),Z5341,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2302 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z318,Z3719,Z318,Z318⟩,⟨Z1137,Z4789,Z1137,Z1137⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,⟨(R u93 Z1281 93),Z4931,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5665,Z1974,Z1974⟩,⟨(R u120 Z2763 120),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z724,Z4314,Z724,Z724⟩,⟨Z1419,Z5212,Z1419,Z1419⟩,⟨Z2186,(R (R Z6749 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3062 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R (R Z7475 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4347,Z883,Z883⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨Z2232,Z6813,Z2232,Z2232⟩⟩,⟨⟨Z184,Z3570,(R (R Z7793 u64 64) u128 128),Z184⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨(R Z1653 u80 80),Z5418,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6958 u64 64) u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z359,Z3800,Z359,Z359⟩,⟨Z1180,Z4820,Z1180,Z1180⟩,⟨Z1849,(R Z5543 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z7099,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,⟨Z1345,Z4973,Z1345,Z1345⟩,⟨Z2043,(R Z5726 u103 103),Z2043,Z2043⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7382 u64 64) u128 128),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R (R Z7551 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z932,Z4399,Z932,Z932⟩,⟨(R u29 Z1477 29),(R Z5269 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2252 60),Z6857,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨(R u93 Z1076 93),Z4676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6986,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z389,Z3982,Z389,Z389⟩,⟨Z1207,Z4844,Z1207,Z1207⟩,⟨Z1867,(R Z5590 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z7131,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z567,Z4212,Z567,Z567⟩,⟨Z1381,Z5007,Z1381,Z1381⟩,⟨(R u45 Z2095 45),(R Z5791 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7417 u16 16) u80 80),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7635,(R u1 Z92 1)⟩,⟨Z984,Z4471,Z984,Z984⟩,⟨(R u93 Z1527 93),Z5318,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,Z6891,Z2279,Z2279⟩⟩,⟨⟨(R Z294 u78 78),Z3683,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1117,Z4772,Z1117,Z1117⟩,⟨Z1788,Z5468,Z1788,Z1788⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,⟨Z1239,(R Z4877 u103 103),Z1239,Z1239⟩,⟨Z1945,(R Z5625 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z7176,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z607,Z4260,Z607,Z607⟩,⟨Z1406,Z5195,Z1406,Z1406⟩,⟨Z2161,Z6732,Z2161,Z2161⟩,⟨(R Z2996 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7705,(R u65 Z130 65)⟩,⟨Z1001,Z4531,Z1001,Z1001⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5355 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2313 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z329,Z3733,Z329,Z329⟩,⟨Z1143,Z4800,Z1143,Z1143⟩,⟨Z1825,Z5514,Z1825,Z1825⟩,⟨(R u113 Z2518 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4032,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1293 93),Z4942,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,Z5674,Z1984,Z1984⟩,⟨Z2770,Z7224,Z2770,Z2770⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4322,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u60 Z1423 60),Z5216,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,(R (R Z6780 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨Z907,Z4352,Z907,Z907⟩,⟨Z1456,Z5248,Z1456,Z1456⟩,⟨Z2238,Z6820,Z2238,Z2238⟩⟩,⟨⟨Z188,Z3578,(R (R Z7822 u64 64) u128 128),Z188⟩,⟨Z1033,Z4603,Z1033,Z1033⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5423 u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2382,Z6963,Z2382,Z2382⟩⟩,⟨⟨Z366,Z3825,Z366,Z366⟩,⟨Z1193,Z4828,Z1193,Z1193⟩,⟨Z1854,Z5552,Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z7108,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z550,Z4103,Z550,Z550⟩,⟨Z1351,Z4982,Z1351,Z1351⟩,⟨(R Z2055 u56 56),Z5738,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2869 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R (R Z7560 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z941,Z4404,Z941,Z941⟩,⟨(R u93 Z1486 93),Z5278,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2256 60),Z6865,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u14 Z262 14),Z3633,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1088 93),Z4738,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1751,Z5447,Z1751,Z1751⟩,⟨(R Z2457 u16 16),Z6994,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z398,Z3990,Z398,Z398⟩,⟨Z1215,Z4852,Z1215,Z1215⟩,⟨Z1871,(R Z5600 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z575,(R Z4222 u103 103),Z575,Z575⟩,⟨Z1385,Z5016,Z1385,Z1385⟩,⟨(R u109 Z2121 109),(R Z5817 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,Z7646,(R u1 Z102 1)⟩,⟨Z989,(R Z4484 u103 103),Z989,Z989⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5329,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2289 u124 124),Z6896,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3691,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1121,(R Z4776 u103 103),Z1121,Z1121⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4012,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u120 Z1243 120),Z4889,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1951,Z5638,Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4270,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1410,(R Z5200 u103 103),Z1410,Z1410⟩,⟨Z2171,Z6736,Z2171,Z2171⟩,⟨(R u127 Z3038 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨Z148,Z3533,(R (R Z7740 u64 64) u128 128),Z148⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨(R u93 Z1593 93),Z5375,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z340,Z3741,Z340,Z340⟩,⟨Z1147,Z4804,Z1147,Z1147⟩,⟨Z1829,Z5523,Z1829,Z1829⟩,⟨(R u49 Z2524 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4071,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z4954,Z1310,Z1310⟩,⟨Z1999,Z5688,Z1999,Z1999⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7243,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4328,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1427,Z5224,Z1427,Z1427⟩,⟨Z2211,(R (R Z6784 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7458 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7463 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4336,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1432 60),Z5229,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2217,(R (R Z6790 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z164,Z3545,(R (R Z7762 u64 64) u128 128),Z164⟩,⟨Z1017,Z4567,Z1017,Z1017⟩,⟨(R Z1628 u64 64),Z5384,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3761,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1155,Z4813,Z1155,Z1155⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z7083,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,⟨Z1328,Z4966,Z1328,Z1328⟩,⟨Z2031,Z5711,Z2031,Z2031⟩,⟨Z2787,(R (R Z7296 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z7490,(R u1 Z36 1)⟩,⟨Z923,Z4380,Z923,Z923⟩,⟨(R Z1464 u124 124),Z5258,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2244,Z6841,Z2244,Z2244⟩⟩,⟨⟨Z194,Z3594,Z194,Z194⟩,⟨Z1038,(R Z4628 u103 103),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1199,Z4833,Z1199,Z1199⟩,⟨Z1860,(R Z5561 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z7113,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z557,Z4196,Z557,Z557⟩,⟨Z1358,Z4993,Z1358,Z1358⟩,⟨(R u120 Z2072 120),(R Z5761 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2878 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z7611 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z960,(R Z4439 u103 103),Z960,Z960⟩,⟨Z1500,(R Z5287 u103 103),Z1500,Z1500⟩,⟨(R u60 Z2262 60),Z6874,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z276,Z3672,Z276,Z276⟩,⟨Z1101,Z4744,Z1101,Z1101⟩,⟨Z1760,Z5457,Z1760,Z1760⟩,⟨Z2466,(R (R Z7008 u64 64) u128 128),Z2466,Z2466⟩⟩,⟨⟨(R Z405 u80 80),Z3996,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,Z4861,Z1230,Z1230⟩,⟨(R Z1920 u103 103),(R Z5609 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u56 56),Z7153,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4231,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1393,(R Z5030 u103 103),Z1393,Z1393⟩,⟨Z2151,(R (R Z6716 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u60 Z2962 60),(R (R Z7426 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7660,(R u65 Z117 65)⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨(R u29 Z1556 29),Z5334,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z6906,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z310,Z3715,Z310,Z310⟩,⟨Z1128,Z4785,Z1128,Z1128⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z7060,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4020 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1248,Z4928,Z1248,Z1248⟩,⟨Z1971,Z5657,Z1971,Z1971⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7196 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4294,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨Z2183,Z6743,Z2183,Z2183⟩,⟨(R u60 Z3055 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R (R Z7470 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4343,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1442,Z5237,Z1442,Z1442⟩,⟨Z2224,Z6801,Z2224,Z2224⟩⟩,⟨⟨Z175,Z3566,Z7777,Z175⟩,⟨Z1024,(R Z4591 u103 103),Z1024,Z1024⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5392 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6952,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z354,Z3793,Z354,Z354⟩,⟨Z1170,Z4817,Z1170,Z1170⟩,⟨Z1843,Z5536,Z1843,Z1843⟩,⟨(R u113 Z2551 113),Z7095,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,⟨Z1335,Z4970,Z1335,Z1335⟩,⟨Z2037,Z5719,Z2037,Z2037⟩,⟨(R u120 Z2817 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,Z7505,(R u1 Z40 1)⟩,⟨Z928,(R Z4390 u103 103),Z928,Z928⟩,⟨(R u29 Z1470 29),Z5262,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2249,Z6850,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z4655,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6979,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z382,Z3881,Z382,Z382⟩,⟨Z1203,(R Z4841 u103 103),Z1203,Z1203⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z7128,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z562,Z4207,Z562,Z562⟩,⟨Z1368,(R Z5004 u103 103),Z1368,Z1368⟩,⟨(R u120 Z2076 120),Z5774,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7414 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R (R Z7626 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z979,Z4451,Z979,Z979⟩,⟨(R u29 Z1505 29),Z5313,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z6887,Z2273,Z2273⟩⟩,⟨⟨Z286,Z3679,Z286,Z286⟩,⟨Z1111,Z4769,Z1111,Z1111⟩,⟨Z1765,(R Z5465 u103 103),Z1765,Z1765⟩,⟨(R (R Z2484 u80 80) u128 128),Z7017,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u120 Z1236 120),Z4870,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1937,Z5618,Z1937,Z1937⟩,⟨(R u120 Z2667 120),(R (R Z7169 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z601,Z4254,Z601,Z601⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨Z2158,Z6722,Z2158,Z2158⟩,⟨(R u126 Z2989 126),(R (R Z7430 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R (R Z7677 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z998,(R Z4524 u103 103),Z998,Z998⟩,⟨(R u93 Z1580 93),Z5342,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2303 45),(R (R Z6931 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z320,Z3721,Z320,Z320⟩,⟨Z1138,Z4790,Z1138,Z1138⟩,⟨Z1822,Z5511,Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z499,Z4027,Z499,Z499⟩,⟨(R u93 Z1286 93),Z4932,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R u120 Z2764 120),Z7203,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4316,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u60 Z1420 60),Z5213,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,(R (R Z6763 u64 64) u128 128),Z2187,Z2187⟩,⟨(R u60 Z3066 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u65 Z26 65)⟩,⟨Z894,Z4348,Z894,Z894⟩,⟨Z1450,Z5241,Z1450,Z1450⟩,⟨Z2235,(R (R Z6817 u64 64) u128 128),Z2235,Z2235⟩⟩,⟨⟨Z185,Z3572,(R (R Z7802 u64 64) u128 128),Z185⟩,⟨Z1029,Z4599,Z1029,Z1029⟩,⟨(R Z1654 u128 128),Z5419,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2360 109),Z6959,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨Z1181,Z4821,Z1181,Z1181⟩,⟨Z1850,Z5544,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z7100,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,⟨Z1347,Z4974,Z1347,Z1347⟩,⟨Z2045,(R Z5727 u103 103),Z2045,Z2045⟩,⟨(R u127 Z2828 127),(R (R Z7398 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,Z7552,(R u1 Z45 1)⟩,⟨Z933,Z4400,Z933,Z933⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5270,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2253,Z6858,Z2253,Z2253⟩⟩,⟨⟨(R u14 Z255 14),Z3619,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1077 93),Z4734,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨Z2435,Z6990,Z2435,Z2435⟩⟩,⟨⟨Z391,Z3984,Z391,Z391⟩,⟨Z1209,Z4849,Z1209,Z1209⟩,⟨Z1868,Z5593,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z7137,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z568,Z4215,Z568,Z568⟩,⟨Z1382,Z5012,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5796,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7418 u16 16) u80 80),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7638,(R u1 Z99 1)⟩,⟨Z985,Z4472,Z985,Z985⟩,⟨(R u93 Z1528 93),Z5321,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,Z6892,Z2281,Z2281⟩⟩,⟨⟨(R Z295 u78 78),Z3684,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1118,Z4773,Z1118,Z1118⟩,⟨Z1789,(R Z5473 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2491 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4009,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u120 Z1240 120),(R Z4878 u103 103),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1946,(R Z5626 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z7181,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z611,Z4262,Z611,Z611⟩,⟨Z1407,Z5197,Z1407,Z1407⟩,⟨Z2162,(R (R Z6733 u16 16) u80 80),Z2162,Z2162⟩,⟨Z2999,(R (R Z7435 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7734,Z141⟩,⟨Z1002,Z4532,Z1002,Z1002⟩,⟨(R u93 Z1590 93),Z5358,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2314 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z331,Z3735,Z331,Z331⟩,⟨Z1144,Z4801,Z1144,Z1144⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R u113 Z2519 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4055,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1304,Z4947,Z1304,Z1304⟩,⟨Z1987,Z5675,Z1987,Z1987⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7235,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z750 u13 13),Z4324,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1424,Z5217,Z1424,Z1424⟩,⟨Z2204,(R (R Z6781 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R (R Z7486 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z908,Z4369,Z908,Z908⟩,⟨Z1460,Z5249,Z1460,Z1460⟩,⟨Z2239,Z6822,Z2239,Z2239⟩⟩,⟨⟨Z189,Z3579,(R (R Z7826 u64 64) u128 128),Z189⟩,⟨Z1034,Z4604,Z1034,Z1034⟩,⟨(R (R Z1658 u80 80) u128 128),Z5424,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z6964,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z369,Z3830,Z369,Z369⟩,⟨Z1195,Z4829,Z1195,Z1195⟩,⟨Z1855,Z5553,Z1855,Z1855⟩,⟨Z2574,Z7109,Z2574,Z2574⟩⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,⟨Z1353,(R Z4983 u103 103),Z1353,Z1353⟩,⟨(R Z2056 u56 56),(R Z5753 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2870 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3422,(R (R Z7563 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z953,Z4422,Z953,Z953⟩,⟨(R u93 Z1489 93),Z5279,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2258 60),(R (R Z6868 u64 64) u128 128),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z263,Z3635,Z263,Z263⟩,⟨Z1091,Z4740,Z1091,Z1091⟩,⟨Z1753,Z5448,Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),Z6995,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z3991,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1218,Z4853,Z1218,Z1218⟩,⟨(R u45 Z1873 45),Z5601,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z7145,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z579,(R Z4223 u103 103),Z579,Z579⟩,⟨Z1388,(R Z5021 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2122 109),(R Z5818 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,(R (R Z7651 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z990,Z4491,Z990,Z990⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5330,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2291 u124 124),(R (R Z6900 u64 64) u128 128),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z300,Z3707,Z300,Z300⟩,⟨Z1122,Z4777,Z1122,Z1122⟩,⟨(R Z1813 u103 103),(R Z5481 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4014,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1244,Z4922,Z1244,Z1244⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨(R Z2731 u125 125),(R (R Z7190 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z616 u80 80),Z4272,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,Z5201,Z1411,Z1411⟩,⟨Z2176,Z6738,Z2176,Z2176⟩,⟨(R u127 Z3042 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨Z158,Z3536,(R (R Z7747 u64 64) u128 128),Z158⟩,⟨Z1006,Z4555,Z1006,Z1006⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5376,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2322 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1148,(R Z4805 u103 103),Z1148,Z1148⟩,⟨Z1830,(R Z5524 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2525 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨Z1315,Z4955,Z1315,Z1315⟩,⟨Z2001,Z5693,Z2001,Z2001⟩,⟨(R u120 Z2776 120),(R (R Z7277 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4330,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u60 Z1428 60),Z5225,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2212,(R (R Z6785 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7459 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30297 ok30297)
