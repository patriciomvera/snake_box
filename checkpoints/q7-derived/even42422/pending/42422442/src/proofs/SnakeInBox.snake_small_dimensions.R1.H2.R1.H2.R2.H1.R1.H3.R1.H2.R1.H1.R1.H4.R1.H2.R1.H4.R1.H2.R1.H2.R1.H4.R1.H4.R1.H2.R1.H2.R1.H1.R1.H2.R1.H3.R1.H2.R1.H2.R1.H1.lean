import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s30283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 112161863598126) (lf 15369347237) (lf 15369347237)) (node (lf 4362477601) (lf 7896125303430559924288) (lf 4362477601) (lf 4362477601)) (node (lf 6510288929) (lf 7231916391796985692180) (lf 6510288929) (lf 6510288929))) (node (node (lf 1006739467) (lf 3408215) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 6420169582758764707864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 1098979471933243424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670533) (lf 878288798956634136) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 9297870667660967264284) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 6789068426640514777096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 9076843016143592292400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119309428007061) (lf 1080987066810892384) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638600) (lf 7231952416195958210572) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7852466233))) (node (node (node (lf 1597587) (lf 3440943) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1135017065582280776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9002947938064399990804) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 6420241640352802766872) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 101163324604448) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 1044949469739221024) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834835) (lf 900827138327379996) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 8855301932278463594524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 9003056044246666379320) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85837127537679366701088780) (lf 116558433779736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564843) (lf 7527082325669036064814) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 9002983962463372509196) (lf 1810643) (lf 1810643)) (lf 16577847487))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 131954281152576) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 698136016694919176) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 8560081966206000955414) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446957) (lf 7084369463003828371480) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 11141341222) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 118758262374436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7895918115861830975622) (lf 918828892922937388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 7084333437505344225310) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 9002983960264349253640) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104664461525) (lf 8781623064364780814404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 123155772080156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7822338317239982850094) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 6789194530728616263694) (lf 8389369941) (lf 8389369941)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 14362001486) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 1071941932861472780) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 882796790993436704) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (node (lf 1080969475564880044) (lf 8855337958876459368472) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430988) (lf 1044942876092203076) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192090799) (lf 129753513033766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092846101) (lf 963877535526600768) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 8855301933377975222302) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 9395503116) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 130857722298476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10625756950164884652056) (lf 95669054717996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228309023) (lf 7822338320538517733428) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 8559964871516177481748) (lf 6510338135) (lf 6510338135)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 123156980039726) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 963875879145553984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890961617) (lf 7969822183543728963604) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476787339) (lf 3539287) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7379400274593406222360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 936833944576983060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 1044942872669356064) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822122132367603810436) (lf 900827138058944536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593222676) (lf 7527055294175667142684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 9002677715489687502856) (lf 119311307530437) (lf 119311307530437)) (node (lf 7583965233) (lf 114361557975096) (lf 7583965233) (lf 7583965233))) (node (node (lf 972878684850667668) (lf 1135039058432458864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 1008925627771322520) (lf 8560117989505461846028) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 7047159865))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 12214452278) (lf 15637733541) (lf 15637733541)) (node (lf 112713432342661) (lf 9298122893429356281928) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 828744798566613014) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 7822194189957278826520) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 130852286480416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 1071975465952673824) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171548823) (lf 774708756708950046) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 8265042150715703230492) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 114362363281476) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 138548666662936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 7084369475098456277038) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 9002677718788222386190) (lf 1827019) (lf 1827019)) (lf 15973728446))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279761125512) (lf 116561655005256) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 882790748243132424) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 107762206408726) (lf 7852564549) (lf 7852564549))) (node (node (lf 95667109314694) (lf 10939990040) (lf 95667109314694) (lf 95667109314694)) (node (lf 1369155863667154990) (lf 8264961083723387158552) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750395977) (lf 828759096714264624) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 134151425392676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551422750854) (lf 1080971124496269356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 810734799580200990) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 5534689831825006821388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980628) (lf 129756331606096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 999903581552459918) (lf 95668115193886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 9002839848374808018958) (lf 8389369885) (lf 8389369885)) (lf 3514795))) (node (node (node (lf 747680011046158471) (lf 3457357) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59926672416781) (lf 117661971955796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874766045320) (lf 78073580224526) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7047274535) (lf 11811553312) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1080947480969461784) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 13959913552) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 107763951239216) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846089) (lf 1080971125838446656) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 8855355976573503766558) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 1071933684510359564) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 8781695132953935151192) (lf 7986913337) (lf 7986913337))) (node (node (lf 319523) (lf 109962706092076) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 9298239976024551850036) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 792714901499150356) (lf 6376054815) (lf 6376054815)) (lf 3408153)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 105565196386356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115490054320) (lf 8855392024062220468288) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 7674728321559367811092) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42333143932939) (lf 3539291) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349391) (lf 6346391613663047041048) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 82471626735638) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 13959299104) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 1008913529116033048) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573461) (lf 7379508363183486566428) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 882780298318970888) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074449) (lf 130854232637496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 8265060173910305767468) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 118756651761676) (lf 778323) (lf 778323)) (lf 8389566573))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 131953610063926) (lf 15637733513) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 8855392030659290234956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 972859988789952534) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3252619) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781442908838841073806) (lf 7379481339386699038744) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407095882) (lf 792723704772952100) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 132507057873101) (lf 91270471270436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 1080949679992717340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 98966515908636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 9297978763947629002798) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 792711602964267022) (lf 1663131) (lf 1663131)) (lf 1024065))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 138551887888456) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 85221546655756) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 129752439291926) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 864774696573861912) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 882806692436803640) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298240007368016167084) (lf 96768163708966) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31337759301653) (lf 918841538447507508) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 7969660049559096819724) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 127557845188696) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 35736342749209) (lf 109961766567966) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091053) (lf 7822284277342989189172) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 118756785979406) (lf 15101304989) (lf 15101304989)) (lf 3211529))) (node (node (node (lf 1188989885655097350) (lf 3457359) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 97318390292645) (lf 123159664394326) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 828740405016592398) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1062946276330831904) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308920467) (lf 8855446045267516456984) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 15973179502) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 118759067680816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 1135017070347386952) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 8855401012569777553438) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 7969732107153134878732) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986815065) (lf 9076897081329353392216) (lf 7986815065) (lf 7986815065))) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 8855301946572114755638) (lf 1564855) (lf 1564855)) (node (lf 15101321375) (lf 936830091722489876) (lf 15101321375) (lf 15101321375)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 116560312827956) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 127553281785876) (lf 876645) (lf 876645))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 711652309242986520) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1044920335768289302) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 15972810784) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7527136358968959959068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 90169080578056) (lf 134705007206549) (lf 134705007206549)) (node (lf 132506789224625) (lf 8560262128882793775160) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 8855401020266358947884) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 8560226075896518934540) (lf 1007699) (lf 1007699)) (lf 139104597409980))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 12885540928) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852101) (lf 1135039055815114830) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407095822) (lf 1044925283906158628) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 130307900154029) (lf 101166076067876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 1135014319085289502) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 6641602572536254922782) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 135249057988616) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 8560226106682844512324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86440483642843358226989070) (lf 112160655638556) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 6493992582353198022670) (lf 6510321741) (lf 6510321741)) (lf 925793))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 123158993305676) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 882790748511567884) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 11006148640) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8855301930079440338968) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 13153894427) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 7969876236634862157862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31338296188949) (lf 963877534855512118) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515577) (lf 7379562407478526738462) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 9002686724887965515788) (lf 5973401673) (lf 5973401673)) (node (lf 16577880247) (lf 135254426697816) (lf 16577880247) (lf 16577880247))) (node (node (lf 53328528777241) (lf 117658348077086) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592311) (lf 7527172400960118521908) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 8560262105793049591822) (lf 16980353229) (lf 16980353229)) (lf 3178765))) (node (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 138553498501216) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 936833944174329870) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 12348489760) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 16912769148) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987412517) (lf 7379409283991684235292) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 5460866824533992112136) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856716849) (lf 135251742343216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307280507017) (lf 1008922877850550356) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719513) (lf 6715425585324827770924) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493385) (lf 96766418878476) (lf 123709622493385) (lf 123709622493385)) (lf 958553)) (node (node (lf 10773348923200854310916) (lf 98967723868206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1098959680723746836) (lf 1843297) (lf 1843297)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 90119) (lf 90119)) (node (lf 12148056197) (lf 11677581358) (lf 12148056197) (lf 12148056197)) (node (lf 96716463925156082222497824) (lf 8855355995265201438784) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510223393) (lf 96766955749396) (lf 6510223393) (lf 6510223393))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 6641530511643681980440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 828747553519894548) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 13153894432) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136348821) (lf 810737553325326360) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 7527046286976412385308) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 81372987424776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 107764488110136) (lf 7584161873) (lf 7584161873))) (node (node (lf 119309428007049) (lf 1080987068958376032) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 1008925627905638552) (lf 101164465455116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 860249))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 8855392028460266979400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 9002983966861419020308) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221931) (lf 6641602569237720039448) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 107762541953056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 1062963868517138464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879251) (lf 918841536836894748) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 7969822176946659196936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 9076843020541638803512) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736280084) (lf 117657945423896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564827) (lf 810743595673223214) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 9003056020057410568204) (lf 1810635) (lf 1810635)) (lf 16510730462))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 138551351017536) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 698139315229851656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 101165136543766) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381430828) (lf 7379517368183718068248) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 936839992360697894) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 127554355527716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026205551489900690) (lf 918841537910636588) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 9297942726354516951070) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878962176150) (lf 639588115048153100) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104664461493) (lf 9002983993249698086980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 855771350710796430) (lf 131951865233436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 8855355985369596788782) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 9002803819577788989454) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 15033172046) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 698139315632504846) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9003074085041038983332) (lf 936839987327189024) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 9298059816646293913624) (lf 1466419) (lf 1466419)) (node (lf 131956429430984) (lf 1071964473856475204) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194343) (lf 8560262118987189125158) (lf 16175194343) (lf 16175194343))) (node (node (lf 31338296188937) (lf 1008911880586788928) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543159) (lf 9298023791147809767454) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 936825693675978764) (lf 5973385289) (lf 5973385289)) (node (lf 974965) (lf 134156257230956) (lf 974965) (lf 974965))) (node (node (lf 10625756967207516225560) (lf 98967589650476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 8855355988668131672116) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 8707538824106122330132) (lf 6510338127) (lf 6510338127)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 131953073193006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 1080969471202017344) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 8707691946493453205524) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7526974227183351070744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1044920335634071572) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 1062957271447273504) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957885309074) (lf 918841536568459288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740197) (lf 8855220867485170778140) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 82472499068936) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107241) (lf 118759604551736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667656) (lf 1135039060579942512) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 8855301941074556616748) (lf 499755) (lf 499755)) (node (lf 778333) (lf 8707691942095406694412) (lf 778333) (lf 778333)) (lf 13872483031964266987576))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 116560447045686) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 882787994900365334) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3309933) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131404458745999) (lf 8855211858086892765208) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 134148203479067) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630434348) (lf 1098997064119549984) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 100615582834823) (lf 878296495940796446) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 7969876220142187741192) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 118760409858116) (lf 16577880243) (lf 16577880243))) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295240175770) (lf 7527091332868290822190) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826971) (lf 675618011578810382) (lf 1826971) (lf 1826971)) (lf 135255903944894))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432230536) (lf 117661166649416) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745161) (lf 10402988040) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 114359276273686) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988618) (lf 13087473688) (lf 95668115988618) (lf 95668115988618)) (node (lf 1369155863667154988) (lf 9297978751853001097240) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843418185) (lf 882802294390292528) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 8560262117887677497380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 7822230222052832739358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 666609712812425228) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 130855843250256) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 18144022470681) (lf 98966650126366) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685058205) (lf 9297978767246163886132) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 107761669537806) (lf 15101305045) (lf 15101305045)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 738675560569667598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 936845484885409824) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657363) (lf 1335374) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 7896161310237346398232) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 14496784472) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 7969876242132420296752) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054252200188107210772) (lf 1135012670153392192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 1080950779504345118) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 1098955282677235724) (lf 6510288921) (lf 6510288921)) (node (lf 974953) (lf 9003056061838852423768) (lf 974953) (lf 974953))) (node (node (lf 1351843) (lf 112161729380396) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 828743699054985236) (lf 6375989279) (lf 6375989279)) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 109963242962996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 9298113881832055013440) (lf 565315) (lf 565315)) (node (lf 123709958062288) (lf 7969876226739257507860) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 7084261376612771282968) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 747682760361295894) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 14496235552) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7084369465202851627036) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 9127067656) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 134152767569976) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286299) (lf 95667712540696) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 9298077842039919706156) (lf 417835) (lf 417835)) (node (lf 778315) (lf 127552744914956) (lf 778315) (lf 778315)) (lf 114852565098911132447113276))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 138550679928886) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 8855401037858544992332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1062931982679539734) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 7822203197156533583896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322848423588720623630) (lf 882795697320525860) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057873069) (lf 96768029491236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 107212987547678) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 1134992876326469660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 127552476479496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566549) (lf 134153572876356) (lf 8389566549) (lf 8389566549))) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 7527136368864564609070) (lf 4362575901) (lf 4362575901)) (node (lf 999920077649821850) (lf 9529720846) (lf 999920077649821850) (lf 999920077649821850)) (lf 8389533793))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 13690847308) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 738675560435449868) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 8560226081394077073430) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 7822284261949826400280) (lf 12953460911) (lf 12953460911)) (node (lf 12396716473473078755400) (lf 12349300792) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 9002803832771928522790) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768329) (lf 954862087988478004) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 7527091324072197799966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 8707529812508821061644) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 129756868477016) (lf 2023543) (lf 2023543))) (node (node (lf 53328528793625) (lf 112160789856286) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091037) (lf 7896071253637961613364) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 127552879132686) (lf 14832804045) (lf 14832804045)) (lf 3227913))) (node (node (node (lf 1188989885655097348) (lf 3244369) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130304007577771) (lf 131955757547606) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 882790748645785614) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1071953475719790624) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 9298239960631389061144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 16375832692) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 127555160834096) (lf 7584211049) (lf 7584211049))) (node (node (lf 101715094462613) (lf 1080976073842098252) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 9002749775282748817420) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986815033) (lf 9003074085033454960744) (lf 7986815033) (lf 7986815033))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 8855355989767643299894) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 972858889278324756) (lf 1827031) (lf 1827031)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 12282290311) (lf 117659824472116) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 129752305074196) (lf 827427) (lf 827427))) (node (node (lf 9887797121271134789636) (lf 3490145) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 90170355646496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 16375513120) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 864776895597117468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 9002983986652628320312) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1286173) (lf 109961363914776) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 9298239971626505338924) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 8707800028486463782924) (lf 679963) (lf 679963)) (lf 139104597278908))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 116561118134336) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 9298239994716249522262) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 7231916392896497319958) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 7379508360984463310872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1062939682415673380) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 7084324430306089467934) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 7969930263337716285448) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576213) (lf 8781587035567761784900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664234464075638292494) (lf 10469621788) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094009373) (lf 8855301942174068244526) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 6789140487533087719438) (lf 8389402717) (lf 8389402717)) (lf 925761))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 15771984011) (lf 131955086458956) (lf 15771984011) (lf 15771984011)) (node (lf 128107668971721) (lf 10403020812) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 1044925280483049504) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 9298023787849274884120) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 13154607172) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 8560172046994641551398) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 1135014320695902262) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 738667307118886924) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 129757942218856) (lf 16577781975) (lf 16577781975))) (node (node (lf 53330676293661) (lf 123155906297886) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 900818886755680308) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9002983963562884136974) (lf 14832738461) (lf 14832738461)) (lf 3195149))) (node (node (node (lf 13490004101) (lf 3490133) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 138554572243056) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1044920335231418382) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 972878680487821344) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412501) (lf 7526983236581629083676) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 8560262124484747264048) (lf 7584194665) (lf 7584194665))) (node (node (lf 119309428007063) (lf 1135023665269669972) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639129) (lf 7084360466799689891884) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 7674638245168773726220) (lf 123709622493337) (lf 123709622493337)) (lf 958521)) (node (node (lf 10773348927598900822020) (lf 100067235512366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35737953509409) (lf 900825483825446976) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338081) (lf 90169885884436) (lf 6510338081) (lf 6510338081)) (lf 3408159))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 116559910174766) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389105) (lf 9298077853035035983936) (lf 106115691389105) (lf 106115691389105)) (node (lf 106389051217826615441096736) (lf 9002803822876323872788) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 6715317487938654404632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 882790749048438804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 936856480001851424) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 6715398554930970476572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 7969660047360073564168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 7674728341350577111096) (lf 7584161841) (lf 7584161841))) (node (node (lf 828746454143238280) (lf 1135030262339436640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 7084369473998944649260) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 7674674273965792755724) (lf 977398781112287384) (lf 977398781112287384)) (lf 860217))) (node (node (node (lf 1089541) (lf 3506479) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (node (lf 117111747322053) (lf 9298113886230101524552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 9003056024455457079316) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221903) (lf 7084324427007554584600) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1269792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 1098992666072973344) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301511) (lf 954852741669879836) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796967) (lf 7527172387765978988572) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 8707691939896383438856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 9003074058645175894072) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280076) (lf 123155503644696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466539) (lf 8855247898978539700270) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 9003074034455920082956) (lf 1810587) (lf 1810587)) (lf 16510730430))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230564) (lf 112163608428616) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333810761) (lf 85221278220296) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 8560117995003019984918) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3539325) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 819738700300075032) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843434569) (lf 1044926383417786406) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 129753378816036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026202252887867526) (lf 94568939372588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068054) (lf 6051171644292049518604) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664330421) (lf 118761215164496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 999886538786652302) (lf 138548935098396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 9298077843139431333934) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 101164599672846) (lf 8389369933) (lf 8389369933)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 16107044942) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249731208) (lf 698140415144149006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1892455) (lf 1071947978161569824) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 918817892102406168) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1098986071620747332) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 101166881374256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48930482233353) (lf 1008913531800387648) (lf 48930482233353) (lf 48930482233353)) (node (lf 3825655833) (lf 8855337962174994251806) (lf 3825655833) (lf 3825655833)) (node (lf 48933972287513) (lf 1044912086343483404) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913385) (lf 8560262142076933308496) (lf 7986913385) (lf 7986913385))) (node (node (lf 10625756967207516209176) (lf 100067101294636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575607) (lf 1080962874132250676) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 9002686729286012026900) (lf 6510338079) (lf 6510338079)) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 1135012667535769664) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 9002839851673342902292) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 8855139800492854706200) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1071941933398343700) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461640) (lf 1071964470836232224) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230218758660702340) (lf 954852741401444376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 9297942725255005323292) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 8707538817509052563464) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107217) (lf 127555697705016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850651272) (lf 85772107743256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007677) (lf 900814488709169196) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 9002839847275296391180) (lf 761939) (lf 761939)) (lf 1024123))) (node (node (node (lf 4630585349) (lf 3260721) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 117659958689846) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 9298167929425630068808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 10066591766) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010555477762724118670) (lf 6641611576436974796824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 134150821412896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623227781164) (lf 1099005860212703264) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 118207768879239) (lf 878301993499017246) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 7822338307344378200092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856315822162) (lf 8560172030501967134728) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 6051207674188580175886) (lf 1728715) (lf 1728715)) (lf 1024113))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936280432214152) (lf 123158724870216) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101460473106039078920) (lf 972862740790706184) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6778560549) (lf 118757322850326) (lf 6778560549) (lf 6778560549))) (node (node (lf 95668115988614) (lf 10940022812) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702701) (lf 7379562404179991855128) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 11812429872) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 8707836070477622345764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18143619768341) (lf 918841538044854318) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 8855247890182446678046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 7231790286609372577804) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 134154378182736) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 35736342749213) (lf 100066161770526) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980091061) (lf 7527136372163099492404) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 7969876223440722624526) (lf 15101305037) (lf 15101305037)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 3408207) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90673421238059478307651596) (lf 131955623329876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 972874282441244704) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 1597518) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 9298113859841822457880) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 15570526312) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 9002893910262034235440) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84628054252200188107210760) (lf 918844288233209928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362543129) (lf 8855392005370522796062) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 7231862344203410636812) (lf 5973286937) (lf 5973286937)) (node (lf 974937) (lf 9076843038133824847960) (lf 974937) (lf 974937))) (node (node (lf 1368227) (lf 11543363628) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 864791189248278582) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 882786895388737556) (lf 15101321431) (lf 15101321431)) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 112162266251316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 123709823844560) (lf 9002893894868871446548) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060967) (lf 7379409281792660979736) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 10403102742) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 15570108448) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650343447) (lf 1135014318682636312) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 9297978754052024352796) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 972852292208558088) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 8560226100085774745656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 98966247473176) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1080958476085739564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 129751768203276) (lf 1007711) (lf 1007711)) (lf 139104664527037))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 109964048269376) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172895966150788) (lf 9298239989218691383372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 6789140491931134230550) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 8855220865286147522584) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551566) (lf 11007123492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639757) (lf 7969786163542802956324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 963877533244899358) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 8855401011470265925660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856315822102) (lf 129751499767816) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8389566517) (lf 135253084520516) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 864786791201767470) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1062927584633028622) (lf 1810525) (lf 1810525)) (lf 8389533761))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 116561923440716) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 747682759690207244) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 792723697592205344) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 7896071238244798824472) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 936849882931986459) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368015970476) (lf 101166210285606) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31338296188951) (lf 1135006073083625524) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 9002677717688710758412) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 130856380121176) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293663) (lf 10603839518) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 8855301945472603127860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353237) (lf 134149948997646) (lf 16980353237) (lf 16980353237)) (lf 3293449))) (node (node (node (lf 10268778631) (lf 3375445) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 138552827412566) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 882783600545136654) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 1098975073886666784) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 16107462768) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 16510050422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913457) (lf 129754184122416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280507029) (lf 1135019269370642508) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 6715398563727063498796) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 7231871351402665394188) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986683961) (lf 9076897090125446414440) (lf 7986683961) (lf 7986683961))) (node (node (lf 10773132750418740527108) (lf 131952938975276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564847) (lf 1080963973643878454) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 1044916484389994516) (lf 14967038111) (lf 14967038111)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 123157382692916) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 9298239982621621616704) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 134150351650836) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3514795) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 7895918115857467949080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 96767425511456) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 16509747232) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 878307490923020316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 7822284264148849655836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 7231916385199915925512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 9076770962947600744504) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548443) (lf 7084360467899201519662) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 8781587004781436207116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104060407996))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 15637881009) (lf 117660629778496) (lf 15637881009) (lf 15637881009)) (node (lf 44535120437257) (lf 9298240000213807661152) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 96767089967126) (lf 1876069) (lf 1876069))) (node (node (lf 9961593097067773902854) (lf 3391869) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688749) (lf 7822230218754297856024) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 1098968479434702884) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 7969876235535350530084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 7527046288075924013086) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 8560226073697495678984) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 8560262135479863541828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572614550798358) (lf 116558702215196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 9298023799943902789678) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 7231862345302922264590) (lf 6510321693) (lf 6510321693)) (lf 794689))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 138552156323916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 936833944040112140) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 1098968476816801824) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 7822320290746845429784) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159329734856) (lf 13154345028) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856700463) (lf 114360350015526) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 918841539252813888) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 864777995108745246) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 792710503452639244) (lf 5973401625) (lf 5973401625)) (node (lf 16577781943) (lf 134155988795496) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293657) (lf 131951999451166) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 7822320306140008218676) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 9003056021156922195982) (lf 16980353181) (lf 16980353181)) (lf 3244301))) (node (node (node (lf 13490135177) (lf 3539285) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 1071941932995690510) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1044936275599491104) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 734172511369134104) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 711654508266242076) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 9002641686692668473352) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 8707836077074692112432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094446217) (lf 1135023667417153620) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 7527082324569524437036) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 7969786150348663422988) (lf 119311307448473) (lf 119311307448473)) (lf 7852597337)) (node (node (lf 12148121765) (lf 105564793733166) (lf 12148121765) (lf 12148121765)) (node (lf 4362543153) (lf 918839882334961728) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 9002749779680795328532) (lf 6510288977) (lf 6510288977)) (lf 3440927))))) (node (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 117659421818926) (lf 15369281669) (lf 15369281669)) (node (lf 869299194305118384) (lf 954868679756595264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 101165002326036) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 7084252369413516525592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 10403086356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145189) (lf 972885277557686304) (lf 16175145189) (lf 16175145189))) (node (node (lf 6641530511650192507012) (lf 900809545872900120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 8707529810309797806088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129454063665) (lf 8707746009480191049784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972861642219094152) (lf 1135030264486920288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 7527091331768779194412) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 7969822179145682452492) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 729145))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 112162400469046) (lf 11208532105) (lf 11208532105)) (node (lf 125907840344261) (lf 8855401035659521736776) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9003074038853966594068) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3195245) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 7527046284777389129752) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 118757658394656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 1044953867785797664) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 100615985504407) (lf 1008895937198424092) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 7822320292945868685340) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 107761266884616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 9076897063737167347768) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 131951596797976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 9297969756748374245422) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 6051198666989325418510) (lf 1827027) (lf 1827027)) (lf 16510599358))) (node (node (node (lf 11074183301) (lf 3211577) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 13422411848) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933703852041) (lf 738675560167014408) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 9002839852772854530070) (lf 7315693605) (lf 7315693605))) (node (node (lf 86871016292486) (lf 3383707) (lf 86871016292486) (lf 86871016292486)) (node (lf 1369155862660497452) (lf 7822239225953552613400) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192783) (lf 1071947981182058534) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 130852890460196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551489900678) (lf 107213927071788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 7527082316872943042590) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568621101206) (lf 78074720927756) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 134705544077493) (lf 127557308317776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999903581552459926) (lf 94568603549726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 8855392014166615818286) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 8560117990604973473806) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 16912449614) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 85221680873486) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944167) (lf 882802288551657504) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 13691543628) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 8855355973274968883224) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1107993270875504708) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 8707691961886615994416) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092911641) (lf 1080969474624847936) (lf 48932092911641) (lf 48932092911641)) (node (lf 35737953542169) (lf 9298059819944828796958) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 1062926485121400844) (lf 5973385241) (lf 5973385241)) (node (lf 7986913369) (lf 9003074071839315427408) (lf 7986913369) (lf 7986913369))) (node (node (lf 303139) (lf 105564659515436) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 1135006070466002996) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 738671705165398036) (lf 6376054863) (lf 6376054863)) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 100067638165556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624272048) (lf 7896161332227578953792) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 107762072190996) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 9297861658262689251352) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1098963531162615828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 1098986069003108384) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 1008895936929988632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025331) (lf 7084360458003596869660) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007239381) (lf 828737101985218568) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107185) (lf 129754720993336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 86871619387416) (lf 237595) (lf 237595)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 107761535320076) (lf 1007709) (lf 1007709)) (lf 2072701))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 123157516910646) (lf 15637880999) (lf 15637880999)) (node (lf 7822338331541218279556) (lf 1080976068271784012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 936831191234117654) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 7084333434206809341976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 747687708499165220) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 1099008059235991584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782161559) (lf 878307491057238046) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 8855355975473992138780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996333166656897046) (lf 114358336749576) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1108019665060905138) (lf 129755526299716) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 990895282651873428) (lf 95667980976156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 8855256906177794457646) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 738668406630514702) (lf 1728667) (lf 1728667)) (lf 1024097))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 131954818023496) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098593320968) (lf 698136016963354636) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15906709733) (lf 127553416003606) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 7527136356769936703512) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 936845489918836784) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 7231916401692590342182) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13745439023113) (lf 1135014320159031342) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9297969747952281223198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 7674512144379207122956) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 135253889826896) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 53328528793629) (lf 105563719991326) (lf 53328528793629) (lf 53328528793629)) (node (lf 12684992669) (lf 864790089736650804) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 9002893891570336563214) (lf 16980386013) (lf 16980386013)) (lf 3178761))) (node (node (node (lf 1188989884648439812) (lf 3440975) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 138552693194836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 792718756098211854) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 1044931877552914464) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 8855401009271242670104) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 15838961772) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 1008916280780783688) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11511056563710617616408) (lf 9298113863140357341214) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622509781) (lf 90169349013516) (lf 123709622509781) (lf 123709622509781)) (node (lf 974905) (lf 9003074076237361938520) (lf 974905) (lf 974905))) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 9932374036) (lf 1843423) (lf 1843423)) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 12080234548) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 118757188632596) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026184060943) (lf 7526983234382605828120) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 972862741730230294) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 15838576672) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 878288799225069596) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 7379562406379015110684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 1062924286098145288) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057660081) (lf 8707800052675719594040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 8855392013067104190508) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (lf 139104597410012))) (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 112163071557696) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 1080981565829988430) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6715425574329711493144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 972867689868099620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 9002803831672416895012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 9298239962830412316700) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 134149546344456) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852433461) (lf 7969930296323065118788) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 109961632350236) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 6125057700878335901710) (lf 6510321749) (lf 6510321749)) (lf 8389402689))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 792710508485935116) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 828752495148040224) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 11543273516) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 8265006119719660945432) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579145) (lf 936849885817864248) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 107763280150566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143619751945) (lf 1135014320561684532) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 9076464693983683182604) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 134154915053656) (lf 16577880279) (lf 16577880279))) (node (node (lf 35736342732825) (lf 116558836432926) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 9298023803242437673012) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 8707800029585975410702) (lf 14832803997) (lf 14832803997)) (lf 3326217))) (node (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 131956428636256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 10403037198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577847527) (lf 882806686598234144) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579221) (lf 7084261378811794538524) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1099005862830047336) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 134152230699056) (lf 7584210993) (lf 7584210993))) (node (node (lf 101715094462601) (lf 138551552344142) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 7527055302971760164908) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 91268860657676) (lf 123709622509721) (lf 123709622509721)) (lf 958569)) (node (node (lf 10773348927599370608674) (lf 138550008840236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564831) (lf 8855401025763917086774) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 1062930883167911956) (lf 1826975) (lf 1826975)) (lf 3522845)))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 131953475846196) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 8265060189303468556360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8707800032884510294036) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 8855148807692109463576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 101165472088096) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 972891874627551264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301523) (lf 900809546141335580) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 96766150443016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 8707908139066776682552) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85835946946058649289785356) (lf 10201186328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564851) (lf 7379508373079091216430) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 8707836057283482812428) (lf 1827037) (lf 1827037)) (lf 1139544861982818492))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 123158187999296) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 698134917183275016) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 7674638250666331865110) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593105864873598982) (lf 3416479) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 62126769446959) (lf 9297969744653746339864) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 882796796832153638) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 114360215797796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6715326495144419672198) (lf 878307491996762156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 6641611579735509680158) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 8560262102494514708488) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 8707836088069808390212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550798350) (lf 117658213859356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 9298059828740921819182) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 90169483231246) (lf 6241820749) (lf 6241820749)) (lf 7584096321))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 14227767374) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1062934733606715404) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 792724797103849504) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 12080930868) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 8265042148516679974936) (lf 16174817457) (lf 16174817457)) (node (lf 131955422757064) (lf 936856485035114564) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175194347) (lf 118758396592166) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945329673) (lf 954870336271843392) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 7896071241543333707806) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 882782497342226444) (lf 6510288981) (lf 6510288981)) (node (lf 16577650871) (lf 135255500439656) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808796184) (lf 138549069316126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228309039) (lf 9298059832039456702516) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 82473304375316) (lf 1826911) (lf 1826911)) (lf 3260685))) (node (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161865) (lf 1062950674377408544) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626117) (lf 878287699444989976) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 8855148809891132719132) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 666607513789169672) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 9002983982254581809200) (lf 7584194609) (lf 7584194609))) (node (node (lf 119307280490633) (lf 1008923977362178134) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703129) (lf 7822230229749414133804) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 9002803818478277361676) (lf 123709622395033) (lf 123709622395033)) (lf 7852597305)) (node (node (lf 11611185285) (lf 109962840309806) (lf 11611185285) (lf 11611185285)) (node (lf 4362543137) (lf 7822338327135587500096) (lf 4362543137) (lf 4362543137)) (node (lf 53332287299617) (lf 6494001592850987663380) (lf 53332287299617) (lf 53332287299617)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p30283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433e2eb81aca19b188437650cb84260b24827d04f102543261fd840f1469431e1cd82aca0c70f941a68399080d0c4e20a804520c50c3e29e834302850a8618782a107550c36189830d075501ce0f48072a18b1a3c35450c38e560eaa860c62d0c5e008a831c49f086109ce1508273011209721a4c72707550d161a28349075519be2d4861080e719bc83140718d221b4a000c071000201ca7ffc6910dd905ce0b98ffea17f1c2c33886eca17b097c36950b7882a42da85dc5470d9d42e63f787faa0a709641d54859a0a6216285bc04908ae10ca85ac293042542ce14680cea163010481750af87ee42b62fb81c6a157145c18a810c842b07a40aa8327023a0c8410a453b8ec219dc80e45398a7614e42d950a9852a084a2a3c6310e9115162a285a70a8d3e2e391865d0c75224e32e851320911f5620a8f8a86570cac3f2435591261f521a9c353073e0d52853c03920f51f960f487e4a14b07a4149821301761f8e40b88b10fc5206600381408fcb19a402d82148643206445687e4863b0c841cc831ca147172c2f6860ca143114c329868ca13f167c0b4c3f10f4d057e0a38deb02be39ea0a3c15d02d237ca0a1c1470026050a84ec0d3020d1d462e585790c191d363a886230e991b6600c809f1f211b5636c86210da9426e307845d0c2142662e784db0c21425e1cb87a8a12b13542e684ac903f22bc40f50938e6a1cdc6095091835a034c7c8508f849e0a7a846c34b06860912845c08301550cf6391874a83930e741cb85f103910ce619e83390755088e1f783f3044542261f6834ca10f18e4011508581a60502841c867117e21b2840c3e90815229642788a483f3079c018826b03f141fe34886d6a0fb020c064507b810602ba83cc7230e9d22ee1f4840c91670e5445988ba9f4b06547d285b2a0ef07b483ac67b044541ce1cd83a10c2b0b6420646138c2a167c3094841916a21020d8c193036141c62f8860ca0df020c056506d8332064c056506b89d61cba834c083018d419e0f78253004541967be8383020d418e19482149e4f0f9c2034f1d802a18ea78ccf190efe1df478e4f199e4e1e247b847698ed21d9c78c5061873a0ea4140505f83da19e431d505d81b614e427a505b873a16ca82cd05914421ccc50c50598e6a1cdc53750578a12412282ac06f1017202c829c8b90fa120ae458882aa0a31a0410980cd113d413e45b8826a09b004c00c80c6a09709441564879916a21e2824c41508b200fc21950479482270c0e689dca08b115c34648b3918e21223e2c7c51165107e209841ea08716942d884a4962f079c0fc4af9962e2be40e88a88a083017c03f503f931e07344cc503d855a1bb281dc9a3132e046c4c7503984321bb281bc6710d1940d620986410876107a819c7250b6540c63a2879aa05f034c084502d87ee071a05ac5f707ee1ea2058c0b1001202d27c6c3ef1f1940ae2e98425094940a62f9875f0f4d409e3d28341056940960c883e1022a06f2811c19107c602e40df50218e821cec31d41c7832a071a80fc3eb0bde1e9c33b83c70b9e1e743488110a03b17bc80dc3eb0f514066298901791061ff2208c5d90f3904463cd879d0e46195c31d410b8216002c088440f88220e5c2075015809210ba809c69708ed4046043848f015d3ef61678fbc8fd722d43f5500f87ea1eaa806c6530859402e32181f8a0130fc43d250078a2e160a802c72306861d82801c2ef07554006173834e9fff034c0a24ffd882a07ac02580229ff713a42d94c7d98fa16ca7fcc661009610c242ec89310b93fde45c880a90231c8c3b047c38f8620427fac023011b06640464ff383fe008a7f1c01902911fe67f187f89fe312cc7f7c7c70ffd3fb632d86d29fd7088c33c867b0f553fa60f682229fcf135430647f58ba21fd27f2c3cf035d3f8e463889481e704040798022835f175c0d74fe18ba6147a7e9c1931fa53f7e1e2840c9fbb173426a84a48fbb22c43ee4fdb878e10327e8c1931fa121ae463886a915322c4454483b8e461d223e5c7cb10753f662e783cd0f393f5e45c885890ff231c43f48718fde225a3e3c7c710e1221e44e888691071f144414fd5910e22744214fc983263f227e9c5db1fa30f140d84fcf90ba224c40740a98bb602a27e6c835116a1fc27e4c5dd1f913f2e0ca8199018d3f261e981b09f8f1a443684fbb85a63eea7e2c7c510820cba7e1c251055d3f06339868c9cfb39f43be877f1cf539f673e87811d4d3efe7408eab0f123ab2461c7c911853ef61e184069f770e0c2034fb9814a06c27dbc1ef03e20eaa7dac251050d3ece23985b29f630e6c1574faf80c6031a7d6c3d91f1d3eae42987ef917e1fba7d4c3c904a20b340fe8fa709360a0a7d3c1fd07920a027d2c0db038d20ce45f88329f47105c20c85b29f430b941834f9f8aa2139c2824f9d89ce14c27cdc25107920eaa7ccc18f0b92068a7cbc3cb01ee3dda7caca47017227423e6c7cd10fe14c27c9c99b03ae26da7c8c1b1035a0f2c0864f8f85ca0cba7c6c195024e071a7c5c65d08653e2640480cd916e204a065c0cb00220332411c8af10453e1e06980229f0b06540e44f8389d2148245ec8bf11793e064288f7f918e1fe2400c89d10013df61be8f7b8782101a7bcc3c9050502a60c980a90feb0f3c0d847c98f921fd20d7c19301f206ba7bbc193035d) (ReplayFast.packedGroup 6 0x2ec75f818904823e42017c14b01763afc01782f102fe02f404b8d451b7a369c6d7847f033a29144db85db0359025e6b78ebf017600bc178817f029602f475d84131c6e015c040803308fe37ec60f80d1012e1f643ee800510b6186c20f46178c2e107a05ecdbf1c6e015c75d8d6f1cb2307c019847f010206dc04b87d90fbe1f8440380bd09860782178cebf005e3ee430987d4805f00bc01f8ebf0d520bc401f80bb0312077c7608eb90f023b22354c17f0306224c18e8d6f1cb23ae46fd8ec90e021aa418081ad0bb62f62178c17d0c260bc2763c5f10389307e6b78e59033a37ea178cebf005e00fc6b782f11d8e1c040d685db183d3b1e6b78e5905e237ec0ce8b288fab2934178cec10bfe39620efc51b0fa900be6df8075005d03be53387b1147100be017803f0ca610cc21885d3082a02ec75f80ef02fe060c44990570af6077c338868d0e1612a434b84731d8e18ec01182f101b9077e75f8ec71fea077c71a4ff5838607141cf83a10b5203747fa4ec791d6130c4784e3593aa130c4ed41df863a077c71a40ef805e00fc32984310866105405d824101dd077e6fd8ec71d9212bc0ef40ef9d7e38dc2e98e59031206dc07790270386071483883a10b52023476080230bfe23c2813cebf13aa130c30989daa03f11cc0464e57996a16ca0efc301142d00be01f80bb1d7e395c6df814b1c6e3e446b78eb302fe060c04087011bf6396475c802f033a0fec0db8097208a077a72bcebf04763e447618eb911261dfe3bf8ec89c6b38d40db8e5683c711fc20f40bb80be078c005901f028a0c8c0a081b5204e00e411f82311b7e35bc75980bb1d61407e82881e3007600e480f8ebea0a3017c0f1803f00163afc7dc8179028205141f790f51f0902ee0408059052602ea80fc179203e3962813cdbf1d7e017c0f1803f0072002c03c81451fc600ec0128ec31ade3aec6fd808108fe1e244cd885b0fba025c0718a1306e60b9c18b8eb907820db451a4fe39d8610ec75d41e380be078c7f1807e9f5b3b0c6df8eb11d663eb43348fbf019a227c34087e30c7e3aec1898ec49fc705dc75c4fbf80b242d2416c66904251f8e3208680817f016414982130fc602fa0f1c1e31cb1209e327868c817702ec3f181e88f1311fc81a470188f211fc2408ebb1d8a196421846a986b20c746fd8d6f1f7e3b220f1c05f03c608c43c4461d87f6103c56641e383c6409c1ac90c91d65078e81381e31d7d0b261f781e58be23e120f1c359048a017c03f814b02f205c47dc8653086211e47598eb11b7e3b046fd83fb052601642ff90511ade0c4c76287010592432c4148827105a187430b88a7019a201c35481e903ca078c12f8323033606d47f180aaa0a302040ce802f012e0794822c8070fbd409e11f805f0f1301fc0bc8ec10f123b0a80fcec11ade37ec2ff819d149a26dc805c5d103593fae6df8ec7095e291a7c8cf911d813efe0ce830116213ee676084391d753eb675987071d853e462228ec29f173e8c87442158cd2085273ec0592149231e0c99090917f0fc481348b983263e4245bc66920a1088e0ca8222916b07b47f548b19cfa3efa457c41521f522b60c090aa913b1bc4862489b882a3e2a3b4c7650ed122460f3900a828f058c0a3488fa03e4072446c6532089068e0c781a2837306440dc41bf832206fa42ac5db1f711e4e3c6879283ef079c0fb41f583ce07d20fdc1e703f506960c781a4834f063c0d3419f831e067a0d0c18f0341108e2098422841f0d6c7d641c1832207020dec191037906ee0c881ba83d307a4107421383d2084a108c1e90421211642a88449007215440147f790aa1fda43dc89d1135213e44e887a8faf213c3eb4869915e21a2431c8b510c520d645a88348f8322fc3e04867917e219a425c8c7109520f6463883c900f22b44034873916221ca402c8b110091f6e45c87da800b22dc002459d91221672445c88d0b392136447859c9097222c2ce4395909a0e523e0c84b072900163e08004a19f064c86750a38ade428a0fcc64703f1417620c905ca12f17bc84b5013882e404a811c5eb2045405620a90149f7b0f9c7de500d882a40323fac1930fe903760cb80dc84bb07bc12e4477882e11da0d5c193035506b60c981ac8367064c0d9420b83d6082a217c415085d10d620a843485e707c417944f5883213d20e2c1950389070e0ca81c288631054218442d882a10b2139c1ef04e540a61f890289ff310547fc50fb893210c287cc4e90a810a2e08f8022850b0a141cd828aa1ef1a4436743138cb20c4a87ac5f10b0d43ce2d08540a1e311cc254505183d20a5437a9050a1df19dc348863a844707b411181c28db3176c36c50ed912e21de45f8876a1d73eac20150e9a06616cc06d84f48843104c21042738d2a09ca83ac06703da0d2c83a50a983d242a2873c5150302161285ac6692169439632086670dea1a02452c7d7114a1a02871c50d0b65229e45c88a68fc322dc3f050c584d2191424190c4a1c3413c163430f82f60c3a865c1e9219542de32990b69027204c45b87cf00d9437e2f78610a16f145485b4849918e21241ca50dd87d61032558ca9521ba2ac285ac1e9216943761f981c2a1b7193c348870b0da5436631886eca1af05fc86ac03b00fd149e1f58f7c8a47148c2d08526a1a70f0c14050d18be21842219c4150865)) (q (ReplayFast.packedGroup 6 0x1d54107487d8f76293a3e5c7cb10f9459e0ea8a4c890b11bc24251658ba21fd47bb8041013a03ac011516387c217a408d875503820cbc8b0c8410ff9457e2bb8612a2bb1974218515b8bde44723d9c7b3146a07340ea89b7149a0f3c2e887bb149e44e48acc7b114a1455e33b8110a2ab17bc30651538bda183a8a2c5ef0c1d30b63fb887c959b17ac05c81c08f672b341e187b3185a173c3ce879b1c721b0c8a291478aee40741f585ef0f4e19dc4084c2d878643748a38c2b8f5a2942595c7ad16551ece8a783eb22a20f0c20682dd0f6630ac3d68c2c8f67451c3d98a50a2a30fac1e1914d0819453e52681cf136d45367e485dd04f21e728a5c1fd063144a61e182cf225145262748542a28f0b7452751458b9e1e74366913ea28717b42bb860ea28311bc25b51138c46444a89fc4df0c2544f6399873517b92b36566899aa277173c89cc6c30f392b360e88a3505b2052c56681d121ba28d289bcfef096d2d661f2840c95f327440e8899a959b0f0c1e78af9159a075c0e68a94959b2b340e58b58a26b17c47c651338f3a1a74244513181c6068a897c6290d1944b620383a1050543661f585ef0f4e14ec33b90d8a257040c7bb512987ce1032893c50b0b6544962e88214a247169c30742f982320cba137c2f904dd446e2f6911aa2430ed42df8093223f03a40d3511d8b96183a88dc56f0c1d446643487f2a22f11dc2d951158fde1fa2889c6310d9d3dee1f283711ef5444610b82ac985f17447e84b95972a30bc0498b30a21f17440d84e3987ca0de42054d1b9c72346c02d8d0a9c73014c02a8e38a21b19346dd508582e24212885c99f132602e44c7510980a201b2883c15d006a202c00041a98082043c0c981a90b65441637686210d193e1e0318f86a20741546dd510181aa0bca87fd063075543f603287e0a1f700ac82a90aaa1eb010405750e987ee17dc3d350e7876a0b941ef824f072a21041af832ea1c717bc3d3411d89fe047240ec849103a09b2813c62b21b1198633090269fab3f5429850c98e224282269c5fd09a543162fa8f8495e310dc34647278e4e0bca574cae9097e2bc285ac045085d42ae3218dbaa15319840258434a14b021c809509190560b1a452c6431149418e34c825ca0af18c4310874e8d03190c33386f50d0236ea828c02700a201ba822c02700dd409e0258432914b22940374ff588f2107a7f5c51520293ee63298453115d077e02481de915f0114457484d8b7e139c244886910993eb633690a883c719340f14f9188e21a6a764c2e706a138d62e7879c9bf7206c1aa806e9b7f09c41d54dbd82f241026ddc03104ca2c5a01ac03505fa07ea6dcc505111721e44454db787923ed2340cff711421a026d6c5a70c19369e42f87c303f535160ce89ac80b3016414986692195307e25f899e95df193458b8fcf08412b0e525899b022e2742558c99313320aec4c8489f87420a1a42dc47909bd201e07b83cb0bb63dda402c2a5019112b641f832e894f129c2d184ac8fc30aa43efc6791fd113ce279872b01b9144628890e28fb30eac3eac2770d2a1c023c4c2e7062d1aa6177906a8c37096431d40bf8a3610d202bc297140500be05f802f0c361aa411680568eff1a64380c08504b9186e05f861b04623b0a354cec308c23b0230dc67d0c3518762b5855515dd186e3c18ec288270fc41d543278b9e1e5a190c337028902fe01780bf08c2090476087871d7102fe05f8ec283c3172c28f40bf9b7e02fc758802f086e3afc33487831d663efc38380cd03c1088e2b5855513450786760889f08b21f8c75d40bf9d8608ec02b40bb87ee025e2fb8f8480af1e1475c402f817600bc02b8097017e36b4116822b1b7236ec6d781550c3902fe05d802f00ae025c71b822d04563acc05f8eb881a300cc3c440bf9cb206dc0aa83fb152a0c84566409780ae00bc05d809701a202fc1208db71b5a36ec1938db91b5e05541fd8ac320c62b32068c02f0176015c04b80bf01a10476324842081a309047588eb31d720a4c65a8e371cb206dc0aa8ab0817f08fc04bcdbf00ae02ec04b8ebf1c6e3b0c7588e591f5a3acc33481b71ade020473e409780ae02ec11d822280af36fc02b8097005e02ec116822b1d663ae471b8e5902aa06dc1fd85871d8e103c54940bd872e0d5a02bc057005e02ec7588e37048208fc75c8e591d660c9c0aa83fb132e418c4cc40579d7e3ac404b80bb1c6e00bc05e823b1d663f8c01f807f0022396402b829301a2084c40b882b100a3f8c0db80bf1cfa13142618081058e35bc12f80ab0336439c0f0814d1bf503463348ec2817b3ae405d8e37005e0c9c75c8e371cb205540db8997017a263a04bc0971b7d00be6df811d005e02ec06881830462088e71b8e591d723ac40db832713a202f451240d19d7e05fc0c180d0842b0f147bb40d19c6e3b0c6fd8e591d72015c06881b7042a3ac4030822286430fa40e1422393a2088c33c8fea823b36fc01780bb1d7e38dc72c81b70faa3b1c4e840bd87de070a017c0bb1d7e00bc7f182311c6e36fc7dc8e59036e3f8c0c1817f0296015c6fd8eb91d6208fc06883271d660474149832103d100be6df802f02fe025e05d8e371cb206dc1789026805f00bc01c80bb1d7e025c05e8653086615ec72c8e37036e38d4178c5f7038902f604b889303063ae43bf8ec2812f) (ReplayFast.packedGroup 6 0x321c290830309fa2dfa082c6471b76203441587dd115209a401281050132000c88184370ca219c4134868d0dde1ab43d882ca860333a42238cea820b04142408ce90ce24322082c48319b50136378867104d224a4012839d07520a1c2d881970b4a16bc0cc8c63009a3ff40238655040608dc25581050602120c4958cd1197e3214388815d00aa01b43e780cd00e6339c391874f0d1a116c28f4301873a16943ce819316062df42d285af17260c0407480e3171e2a9c28f857b0f5e2e42180cb7d07460e9c641874b06be1c8c1a78b86820b16942d884ab073a064c2d7879f0a4a04145be8b0317262e3c39c80e9191d0416241892b19a23394642871106022e0434f8b82809b09a4012839d07520a1c2d28caf00aa21643cf8cbd18da19c403585b10b4a253c388804d214212aa026cb9321421cd4399804d16fa04145c7494f8b621694254879117252166134865118da253c338871121421a3465984370c8a107c42c806e98db19c424184811966432475f4c63845232d2630c199032a315615480ce929f0e741d482870b6216942548ebf090227aa455cff71051227624189ea8de30ea41d186f11f960aca378c8ab0de216c42d585a50b5e395a378cc5b115633c44a786f103f22034454882b189e22740cc819518aa253c494804903320654067839d07520a1c0c98c63135a06746334c5f80aa3eb262ac0c518e5313e14b82c696ef033c63e48ab92520e741d482870b62065c0c985a503323ff402384ab1156338c6308c8d090609a4581819d195122ae2d285b10332065c7fe84ab12520e741d48287008e00f4012820318b622ac0cc81971ffa336a455c2690326120c322889d16ee2c0c5be88ab052a217420f842301d2320462182290886322a4a7c94f23ce317a4a7c26504d232ea4a3c947052e0a4c66349478b6216ac2d285af18da0a5463e4945833206540674929925233324a0ccbf052631ca494ccef073a0ea414391e9032e0664494826704d2314c0f5802304d206640cb826718a63ff42d285b1095631541d483a31f960ab4627894105261a944a6494198aa0ea41ce83a30b4a0ab462782930f3a253a494c39d07520a1c8f48cef23da16942d884ab1f9624a2495c92b090211f462c492b98ba120c66f49298752065c1d18199032a0ab449e892b0046251449491ef128124ae0ca8947128624ac8f7c0b918e6120c62751ed873a0ea41438197033210548f5c8d5004547a60cb819903da008c6778c5b04d2236249ec197033224f449d8022a3cf099c62951e5822e06ea818c5d5079a40c28f1c0930349478610b837b04951ac635886bd0c75477e25f85b90126069488c91cea3bb196432b851ca3b71a5c2d951d983de07b415651d78b7a44c28eacfc9008246da8e9c1db03ba263209cc1330272008a8e8c415082e128a8e7c5b92305473635d86af0c75472e39e87430c7504ee1f785f50276071a8e4c62b0c3e1d3a8e3c3ef024e070a8e2c5f50252071a8d3c9b5039e273a038c70d00e12be621e8d208f67469c3d98af8a3871a4c23b51678a6e16ca426c4e70aa614123d9c7b313a221348b38a34a36f17748db51c187620aec8e051b98bba0f4c3cd51878bba461a15ac5dd23710ac615a83a1056103e607c90cea383093c136484d8f66213451a51b389ce212a664c6e7237d30ae2e88610909b27443d98c2b109a292e2e890de90fb008c31a8476909b274452385eb097646f42e891b30322284c1b485ef10fa1364522860f08de15dc52584010f6229441e9884d0f3a1c5c664484d87a63f240d7879d011e292434e884ca37f0fd43d451bd8ba23e5a8dcc0f7236d46ce3d989d1237246ca8ddc5cf21bd46e62e78c2b236e06048a251b787a63dda8dac3d31f92126c20851b3a2b2469e3d98a348c1b17b42bb860c985726dc0e68a348f671ecc61591a6a3631cd439b8c24a35f0fac8ad51ad907a20c28d5c3e7055d46a639c8306a34f0e0c20782df149d453e1f5840698571ecc4e88c2b229d469634e919aa29f453c8d1c3c507062ca27ddc3e71f7546862638a4698571ecc6159147878e173c3cd9145228e467e1e38e38a3370f1c3ce515b87820dfc2054b2b8af6456a594c3eb0815247e2f9901a920f0eec89087390fee23148c447b3923e1ecc4e8919b120e074c594481d849e2072594c3c5032629342e88c2f1eee01041f585ef21be183c3d390110b66144429b8adf81ae248639484f4920f241c3dc8ade84c30984182491f93a22ca48cd89070396248448f888f165524261e0840a920f241c484888f0f5a2b8a8cdc9d1233627448cf8a4f0ba20f1480e90dd0e26437a8cfca4d03a6266a8ced197053d2ca65948a89039e2b7a594c1cb03a62ca28cdc99b039626da8ccc7c1107e0cb28cbc8011049230e8c488c3034d465626c85cd21bd446e2e5911aa327085c157519185be103a8c7c2d3081946361f382d70819166e183883110722124427859b0a09462e12782bd04d9462635285c50f25461e1e9879ca30b0f4c0d7518388de12228c0c4e70aa214c28bfc65700e145f610f9088a2f71d643ae91798d7e1acc31d47b38f6627428bbc377080d45d616c840ea2e707f41748316a2e30b7486e51578b9e0f442f783f10f3a1e9c3d486b722ad44ee1e8913aa2df07f418b516d8cea1a328b5c7c7096d45a62d484a8841f))) (q (q (ReplayFast.packedGroup 6 0xabc00181ed012a008c0718049190d10a60cb81990fc63ff45bf41e398b601b423f8cdb18963334018806d08f2038467680050752065c1ce819303323ff414090db03c62e5437c8cf083c711e486d8199032e3ff432785b10b5616942d78e5719e2099404c81e310521a2c1808ff7085a36ec289864a83c71a2c5c6406d80da312a04dc64f013501b60028ccd01c200c4676864f0b62065c2d585a50b5e06640f18437087a0c0462d8cdb216e3ff46438e5704ca01b404c8cf101371c2c81b40998332065437c8c4f058e42cc63b406d804e20a441787db1fee0d5404c809b03ea000c071806c83c7316c666802712a2078c66d8b9112a20e741d481f3050227ac20a839d075207cc1408197033210a48f5464b8c9633ca214c39d075207cc140842913d125462d885ab0b4a16bc72b8b91004e3334018800501c233b42d881970b4a06647fe84a5045208dc6608cd300aa01bc3e887cf0fa61f6c066882b009a3eb411481eb032e06645bb86910e1619c486d86ed03fe07f4146802312a20da41614b778b620ea42d583a30b4a16bc0cc8195055e2dda5c8cb930f9e03346668265006200140708ced1722099412f85b1032e16940cc8cb51ffa129486d8cf11f5a2f661148cc0972303845c88cec9727333413280e119da41145c8c05518c633025c7c7d100dd078e21e81e295e31ecc651481380aa204c7d641e3a21a3f3c0f147e184ca2782018c0e1006233b23ebc4510fc100c61ce83a90fae0a040188ccd15e208a44a383a3056607ac0cb819903fe2e1e46e802296ff009c0168c5895e30e741d487d7050200c40cc83a9074606540678229055d1f5e018800515e21f5c38a864f07520e8c5bf916d055d2dfe5bf839d074610325bfc0050e2a2c9466647d7800a1f5c38a8ccd0b620ea41d18fdd1f960acc5bf8b25964a2e0c4f382bd14812e0e15d82bf13e92c964f08b2514152dfe66683a907460acc0028715073a2dfc4a3822f080d2dfe5048b3d8f72282a592c2c113f92bc6578845b0b56001438a85a50c1e1382578c0050e2a193c89786d28faf1c5432784970da618a48504031999a0014348870d167a253c5bf864f00e211e459282290fae30fc6238c4904ca4434018880d0fba01346308c408faf0014348870d0c9e2c9411486710fc62bc43eb492b99b6110467547e38056009c62947d7800a193c03884790d221c34338894f19b6316c3eb885f083e193465a822912551f5e3eb87e320a2251463b4b7f81c233b259ec0e1167a33b25bec5ab07461e9a59ec005073a0ea414082290e1a1a44592c67112570ea41d18199032a1bb406382ac81c300141d48197073a0664070866512562a9c7fe8281129d2a9e625896d8886336a495cc4b01c211246744105804e16c42d585a50b5e395c66d8cf119d609948558659111a125c024842d0dea20344078c870a2620ac1aa8cf3058e04143b2828d052a325467a907519811a0604989e08ccb16ac101c3a30f5103866668c4b0d02316c10180270332065c7fe819519e2336c87286411142228c7eb83550842000403784f702960154029892b19823254643813f02ba0382101c6811896333462d8005040619923f1c02720a201bc63b805505523302332c199032e3ff466d86410d22009c32d87050fc6199433486ed19820a341548c7720a21f443e98fd71056107c16384792179253e32c894e8d033334625868118b51f86289842c840733346258aa718b6080c340c67d0b6216ac2d285af1cae43ec340805500a2014c6788cc118ee32543f0833f0499080e33e85b1032e16940cc8ffd094a119466d8ce903d6065c0c9819901a211fc42f896d164a1f5c01182030002011c5ec80e3190d2c0e31886d6954f312c002870d199a16c42d585a50b5e2a9c62d8e570d0233c2553c0050e1a316c6788199032e3ff4377866719b61f8e01386410fc622844518fd706aa108400084f7029624ac64381571949253e24b80709257065c0c98047021124a6348905e91af1964405489d832e066431b9086911b1964228880b892e10c237ec19703324302378c6290dad12a6327871508b61a320fcc64f0e161a320f3c80b00d90016666800519dd0416029814f00d9024638884de809b020404c4005800a0e741d482871252013462d82690b621694048841b090612ac0ca8b3d03262c0c1ce83a3188a07342068b8881230e741d48287125200140268c5b04d2064c624804918863514622404d98b609a40c9803f007601346428d45194501362d285b1007e12ac134889c800b316c3788929073a0ea41438005004a09a467686fd009a1f4440a8829058e0a340488049190e251463b8fbf221233040a7815d0cf23fa464a80e1867e334a048c5b10b4a12ac44e8cda809b18fc2d881970b5616942d781991fae3fdc0fc8e571ffa336c2418443083d0016494804d020a16c42d284a90c8e36ec4078355101a1f7440481e704d200941ce83a9050e22340368025032627ac4d688d7090224ac0488049000a0384644488d800602642408ce8820b01343238dbb101e0d543788929004a06640ca81052206414402a885998ee315466041058e22041433885a5073a1e7c3238dbb101e2174134802507520a1c67988590b62169444684ab19b6120c21187331725216667981f3073a16941d385af19d6110466d8049063e) (ReplayFast.packedGroup 6 0x10dc189896d19d900060008cec867f11e430b432b83d6010c011413f8c9a00b40c9819900de24643e8825f1fae3fd4059406d928a33ba000c04d00d633bc0ca806d00020094016802b005204fc25d832b093e0d52195c193033202cc13f8cb318fe196418984350a2a11a209fccef032606643f180b304fe3afc6598c7f0cb210d4446851b0efa32da000ccef032606641958001015a2514055833f04be09fc42f813f1d7d0cfe23c894f0fc5000619586670fa201bc000805500a2014c63b8cc1192a43f4652833f02c6334a333ccef0b62064c2d585a50b5e06647eb8ff710361bd481a84790ccd206e67785b1032616ac2d285af0332127c333c0b304be09fc33346f5897601ac0ca835588ca2bc2195c007008a1bd4195847906aa3f5c4a78cda8deb010c00385b10b5616942d7825f06aa3fdc333c8911cad0d565c78199032a015402888588657064c058413f8f862242036c04d032e064c0ca806d03da33341958cf10cce1bd440d90e50c8222844518fd706aa1084037800109ee013c029814b192a04fc19f8cd302ba42c4643481b99de065c0cc8cdb082a01140118225009e22923f1c49b093e337a195ccef004a00b401582258b62064c2d585a50b5e066472b822519b501b60368ccc844b127c082c27f016501b6660804d19e20154677819303321bd47d688b700da206c320825f06aa01bc01280b3093e336a026c225009a33bc195810512a233b2195c2250fc633bc348800300c601940278ced18b6330464a802700de1f3c066882d06560a3449e8cf48fc733bc3488003044a018c032804f0e1a2ddc3f18003044a019400a801700d633bc31d865b048d2dde677870d0cee33b462d8cc1192a33a467a8027089237ec19547e399da316c6608c9519d2009c224806f0f9e03341958cf50eee1c8c679422599de1f8c6768ccd18ee089462d4ab182222df2112c95120a21f3c0668fbf198208943c28cd292a3112467484370886254466d494f8c82107a3f1c003009e33bc3f1810500de1f447fb8ced199a02544488cb4820b4184666843719da316c2248443089633a466d894f020925763368fad04260a6c6374951892e3fe24a6ccc3052631e23bec77d1979251624d906c928340fc4c6493d8cee1bb23ebc65d0fad24ee1d4839d0326066405680b100860a0a498c4ab09bd248e01c80ac9233193401b9055162d202e15280ca819f001c06740998326065404c8193032a202a44ec9db03962702026c3a90746000c03282af00991f7605c89ba88f731dc2578cf08853156c08b8c96813302644d581d5138102660ed81cd13b501b614a90e11f5901360ca80ca800b11ec42540038006001403e807b199a0ea40cb839d032606640ca804d004607ac46888cd11920a040e5809911a90136001800500fa064c0ca88cb119e234c018c1cb19490016002800307520e741d1806d00620a0410081ff0d7207ac11a86fd113a18ec203803380663292018c0050006065c0cc803103d6196c01e820b004632941d18f7d0067064c0ca88cf11a607344714031800600c40198095199900ce0cb81930332065446a89c7135a236401181cb00f22642018c005000600c40688ca3199a01b462d84790066326c132910d101a1f740268428921700dc326890b221910a67e58c6681c3101c592406d81c210a4036480ba34e28fa214c031000a1c341ce83a9000600f41408079199a0e8c7e582b3081a02546528193032a2ac44e381cb1359038626f803080e3336c676843f19d501b60cb819900da1894313802280db001400180310752065c1ce81990852008c31980710e2a08e4036407198b606640cb8429004600140018031199a0e741d1880b00e22464116822708120254070893e92330ea40c983a3055e25144a38919127a024c4a6480b800a000c0188ccd07520e7412f8281044e33b41d483a310160abc4a28cc118ee33c47df86f5209e313a405c6fd07520e8c3868fcb055a3ffa214c00500620ea41ce85ab074607ac14080710f51034632c803f08aa202a018cce9000600c40f68429199a316c118822701a233b2485cfcf083d03462d885ab0b4a16bc66d80d110be1f0c8558e56905f10ec66d4829a1561f86848880c81c310041fe8c9e8133038462840319f9600c204ac5b10b5616942d78c5b04ca395a018c39d0752026414080310006333400283a3055a316c04a894703ea192c13287db2156203c42e87e101a225023f0c8d508511f6e63d82931989192e657829318d507d634890be812b333462d83a307520ab41ce80990502025449d82651969025601883a307520ab400185b1032e16940cc8429094a02540fa80228853065c0cc8415007e008a0fac5b10b4a00fc2528a01140612f403d89fe83c729144db809313d103861328c9a813300c400185b1032e16940cc81eb1ffa00f42528023012b000c1ce81930746065462d8cdb08fe248c4988ca5033a072c0e68c87121625740be840680db0a0436940319f96330c62e8003199a0ea40cb839d074606641568c790526237446d8023007a0a043f08ebe800700c4674806d0006336c23f8c5a800701b4625842903c612f4666847901c233b400285b10752065c1ce85ab074616942d78199032a10547fe828121b6316c72b8cf104ca02642578829105e31dc3ed8ff706aa033c0fa806f0002)) (q (ReplayFast.packedGroup 6 0xc836849f00dd014603b8027999a009c0288003074601841d4805d055a020402985ab0b5e017c2a18cef032a1f6c038807300ea2b0a039cc9305263192038c07101a201cc2228cea810316ac2d7805f0a8606544ff8a07139201d4214899280a70144677809b199a08e4001805d074601841d482ad128e025408240518426009c67785ab0b5e2514450831300a61bf4030805d00be150c017806f00e219c40288ccc80df06640c980ab04be41b423c80e119b5014e6778213062625140378081009f41b46778199032602ac35c825f08f22284029802700e204fc0278cb919c2038632681f88103084c8368cef0332064c05586b91142014c4a2802700c2017403884d100a204fa037ccef0426014c8368199032602ac365868c80af193401b811c804f0004625802700ae33bc0ca806f0102000c18980e10f663292070c82f19d102060378213004e015c67783a9073a0e8c1d3819500c201741568ccd198233a463b8fbf05261c1c40b8081105620bc163865911264124189825f012a14541058235063502067ca89fe80df084c0138cef128a000c0408ccd00be01846608c5b194a3254334806e8103017463b4027804e33b2037c081036e39f202bc02700ae01bc22c845d042603846764213800e00e400140e1842633bc0c9819911220382109c0e1086e33bc1d481930b560e8c2d78199015602b412f84790d7204fc027806100ba017c02882ad127a1524017864303f2336a027c193033202b423c80ab04be065c37e804f0046089432081f904263afa112ccdf04271c1c47b404f9f96013a0fcc037095104fe6588ccb006e146a027c1ed09a2013c475411d823a0c0c6d340578002312c677805701c301dc0014073929a333a02bc03900a5009e000802708c2312a013ccef0c9e009c8b6802719de193c81b802707520e8c1578ccd00ae01bc02e894700e60384082c3a9073a278411c828081c30e741d1825f04820382039ccef00ae001c666806f128a0174028c94707520e8c157805080df0004625406d806e193458b40578002000c02b8cef004e193c37e868c804f33bc00080270006014c02bc0391895014e0c98199015600b636280ac804f33bc38583a30e2a00041d48c4b00ba01841568ccd128e0142000ccef0752065c1d1819900020d546668027005a07b433a805319e2015c38a8667082a008c03282b300a20a5c63b405799de009c000802d0cea10dc4134053886e07e2016ccef0002009c21b809b19de0d54013800100a633046668cf1052a00b2029c92b08a60c02016c3a907460abc0168051832a032c501804f88f633a2016ccef06aa33c46668001032e064c229810519b6330402a8fad102620540a58ff7194a055c0b18c8719a622b4083823719e60bd465a864903f5009e677800106aa009c08284530e2a33343278cdb00da000c00b8015009e01bc3e887cf1fae0334016806519823eb467886910ce21bb440d828d0d9e0cfc109402d8b5616942d885af19de00041aa802708a6336c0368c5b199a0414001804f00de1f447fb910d1cae1f3c06687e319e225745ec4027999a0d540008195004e33a40168229196a00ac0298cf10df2015c66d813f009e01448348c7680af07b467781970326066420a849f004602cc027806504be01bc63b87d3052e4242029ccef0002009c0168229196a19d40f68ccd06aa193c348870b00a6336c20a849f0c761df4367405383da01ac0cb839d074606640ca841b0c9a04fc0278053004632541178ca5080e334c3d983fb02c6441c231890502ea321a016cccd19d2009c1aa8cef0002193c1ce819307460664660805500ae07ac0f9827f044a08dc059802d19a611e403787d10f9e3f5c066841f1f5a01cc3248cf119ea33cc348870b0ce21c8c38483fd0c7610244b4405799820154666802706aa33bc000864f196a00ac03787cf019a3eb467886910e1619c409f8cdb0626127c36784150efa015c31d44d187520e8c81e4057994a33a41aa8cef0002193c03581930b56065424f843508ae1d4467581650bfe243c4938937048607341c18962804f33340018ce909a2013c00a801719de00043278c5b004e01bc3e780cd00ae01946608fad19e21a4438586711145015e1d483a318ee1f8c678847b0566015a268c47909a6000c0278ccd000233bc62d809b004e01bc3e787d3019a21cc26844d3a08611e4001804f199a000422b8c5b19d6009c03787d310e61c2426944d1809e33c437c8fad09a23304032847a9147206c36748a183260664448c27f01550416015802d032606642298b7f1966126c082485980ca41a2416c0171e391df633886910c6e18e43be481b8d221df23f1c6710d221c2c1d483a3207a19c438586912072000a28dccef0326066405680ab08f2097c13f8cb10c9a12a620f8fcf162d114e22988d686ab3334003800300860104022800119de146c254822f19b6321c65a835519a51bd60ed81d514f9185e0e78a86895319d40038003008a24ac25486668a373304003800319de000432786170dea1a4438586710a361a44006800f0efb0e742d28ab08deb009402a806f0f9e03347d68cf08c2f001c0018045086e185c333ccdb087a33a230bc7150936137a28dc6cf014e1b421aac64d220d00d63268034809b01344ca80e51361013607480e713190006677804d0002) (ReplayFast.packedGroup 6 0x7fc05382849cfb0b641f48e7387861032643c54b190d397e36087969caf045c0b542a5816a0a9405d4e3587ce463a355c3f10d5537ee0748737060d2dde16f8fda86ab462c5bb83549b7f20d41ca4dbb878e102a333c6670fe10c0617683009b4f0a941704089854e02226a2c2df06ee103a67ac2d3081d33ce32a828499e303a48d44ceb876e170c07481a299d300ec083477d87c21df2673c7f1106a0c12672c11b0bd20cbc8b081bc99c70b5c7934ce18022097266fcfcd060d31662e483bf18b2047266dc01b001a02b263ec3cd18fa102a669c5391cd9334685c851a999f0f9c16b8fda999b0f345c847db8dd21f6a665c007021121661598859055d331e00e800f015533161e687450baa1e7a5f7c0bb07e62fbc2064cc3878246325f7c2a501692ac65588bee99830fb465fc3c115af0dc42054ab195622b5a5f7cab117dd32f61f3915a813f095c04f901e99770f642014cb98c6218a43b04cb7884a3f8265ac67b0ec132ce0f781ed055d32c606391d8826f01748344131826e04c40114b958eca39ba417cb95105d32be2e98ffa9953001c06440898112418a651c0091141327e2ee8193230e31bc34880b49937176420886b518dd0be63aa82f8862713a429285210ae20c4a493c7fd0ccf1fac0b54311893a0f2c0c985db100e0c4433389270dc9306e18b865f063520be4178c1a8f9f0b9c3e74c8d849e3232631c5e90aa6318a64bc245049a01847f44c9580760422649c6751fd1323e2f3886b10fe12dc2cb85308a0f170c07285670a0d323636e893699171d542738551023614c262cc7f718b132262cf851e990f044c0b547ab8ce21eaa642c7551907139c112c5e90449320612882cd050531fe88a816e98ef170c63b4c7da36e0c548dc4c7b8bba46dc18a879e98f3170c1d98c7781ca068a639c05d00c20ab2095c12b22f931be87480b50bee19dc5ec4c6d86fa45d2635c0e51099319e1e487430d921e62046c5a9013a0232632c3bf1f31318e273822498c317cc8df4c5d85ce0d3262dc6e3016931664628792805b00b41404c55838e018c7c24c53879203fc05181aa98a3397c6d8829b1ce51eae33987aa989f00e403f4c4b89ea16ca624c83d0fd9311e02f814495af0d9456b4c4590ee1fa2621c2d91ef90cd68b08334988309341228c3f80c241da3efc0610fbd25161fa8944987b028c1404c198aa63e7245ac115065d1f8e2eb87e28d5b17dc1fb88b48d571d7c3d546198d5a186435549458dd61ba44a24b958f622e525eccfa302212e563dd8c3c97270e841444b918d8210425c7c17b038d16b62d085ad09550ba60f882e8971b120c7824b878b3e45a2145c25507550496092828a96ff0fdc05b8096929f07f412240c38186253a5bed1c116ef207c3f94209841241ba578cf8501062282577c5f71f192b2604488a095871d2418d40f181e203fc0114ab186da0d8c56449838272071a4c0c473114122d645a8065012d25b630f90cc92bb04640b5461b874a0e6c1d4861a92a30e941cd8318929f0304011494d838e3e940a2472f85d61cba4a3c981130618ea174c2e9004525161e48f9b1f6e0bac31d4937a0460f8c8ce47d38eba1f4a493c0f1004524667bb90f50361186e7db861b0755243e0d88f77008241ea46bc6e7016922de0fe8246886b10d423548ad85d60eaa452c6230c3e1d823b8c771063d228e454880c9143071c7c280630191224e7c0840286170f241858dbe912300640a2487d9f1207ea439c7290c75215624d84e0905f1eb460c482b81120972413d0e9127a02d240dc4250afa148a40bc5f707ee1eaa3f1c10303651f6e375863a8fa71d6431d47d18dd23e423e7c3ef075512761e5849c8efb046c2f481bc827f0f240fe82db027e0c7a3b9c2d50db21c723b8c3a505111bf63528d668df303dc1e581b28dcb0f2c7bb46e184a20a0a36cc6e10dca18ea214c3930851107e2ec841e83f30f9c0fc46cb882e21f235cc3bb23bd199e00486d8837717840dd464b897e473a324c1d923ad190e2f491e48c830f448a645ff876e44c22d8c3c92295152601b8aee86430364190451b87760d5208ec3bf023902662fc809889a70f1c59444d180be4212254c3bd231112762eb912a8923173c8a2447b87d20792231cf190eca1dcc3b88f1a8623064c42a41af878a06ba04ac65b012901c6188807080df19740374461878e38d2229c3eb203643bc3d344298bee02d48748f8d0cee1d8220fc4970916416c3ce439387d247121aac5c723c50cfe2e390eb23c50cce2f883318af6183a195c1b123aa02ba192c21b00ba091a180c217211105a62f78168858f173426c860a853b0f3c8b24225a03206f2109c5e9022e06f20fcc2d71f6210220ddc54d1f3906de1f69110824f049c1f7834c827f0e941cc81fd050504762e481a4820b1b3420840d587ea1b9c3d240bf8bd61e9c3d183d70db644dc0df409b87260f64201832505390256021827f04150206248849d0b6501de199838f066101ce2f58ff1037501c606a872680df012405f40539bb61ddc6ec4051832e0664195404f8cae42ea013c1cb03a62702000c0011896084c677805100062514836849f004e08c4027402780a2000c0ca906900a2000c1098cef1142009c21b906d093e04fc0cc83a9032e0e8c15680530c96236c5c34053804e10dc677821300a2)))) (q (q (q (ReplayFast.packedGroup 6 0x172c122817d2246148202cc63f09b202c491686ef1a8e35dc6b0840100b118fe26d84d9016248b438687130dde1e0c31f4d6d84ce35c231fc2271b2a36446b7863f1ada35842008267059601b26b6d22f004a00f401f8d6d1abe099c2008b17059722ac165522f80c201fc0c1857b044e103c2178d6d1abe099c20089e6a45b1c4c6bc522b807e01fc2bd842e9b2f136405887110e1a1c4c6c98d791b2e48a63c18d909b2f365426c84db0c123584200922b0886363c7fc87d71ade48a46cb522b93d2291451a86a508c22942914c7970f22099c4fb522791222282912c10922b6043a911d22314f61a9452d52238d461a8452e5221878a06aa33cc6710cf2091a14cc3dd075e0b94201829910a1487e072866718ed48761e182dd0819323605c8c8ca437071c3d952198be2485e1f481c69f370454812835d124d0a2e1e48f9b05161bb290ac05d00fd484e7858f0308823482908c5cb0a39483e2f69148a41b172c6d6851ca4172b9c55580931519332e0098ccaa4130f048f3840aa40f3d0c3c88f3ea40b0684901c8710c0948061e3879893070fa44c14f838b9615bc7c151ff98ca42e40de51fd878e2e428fdc3f50f49475e2de91d723b31ee44e151d78b7a47648eb86c10b6a466c3de89b49f231ad47c851f9817244da8fbc3b7034547d677984431dd1322e2f48c8aa3df07448f750f587c243d2180c37b060147ce1e290808fa309643e843338b960cca324c3b70c9147c61d480010d3a0e74143433f80563afa174c3bb067d03c61e580f105d20c7a695cd2b087634fa5c2c51b170947be1ee8212a2eb45d44e451ed8022001c055425b84b61a6a025c04b085d47ae8df8d30a3d30f343cf51e7873e0e5c18c51e58906358a8f1c0d70211471e0f591c684130f241418209050d477e2ee879ea3b316ec2de89c48fc70f2c3f140278bf2009a8ebc5bd0b7226e239fc1d9119d0bae175873e9e6f110c79b47cf832a1f3a336c2950cd9228e45186a6a3a70a0c02180aca39f0ecc0d251bfa37e3d428e3c1ef0505470669891bf88863caa8d4c5b90b6e2ffa8d3c5b90b6e29528cecff9085a405432e831c8a8f195c2a386d6a197447c51b466d8cda432a8c4d189085d463e329843298f70f3463d4b2d81ca05aa3b8c5bd0b7216dc596404b80961dc2013c027131e07644d54027804e073c4c6518b879a472c3cf5189879603fc02281aa9607188c581517f8bb6128a8bec9c71356146c4e9517791c2236c15d88d48de3187c378517593f61df450351278e8e0c6239fc73f20d52e361cf906a8deb16ec2dc8a5c819f0024067450f8a1e449a30bcb8d1e2d07760ee861703ba2a4c0ec8af683bb077437a461783a6185a8b6c659085945a61cf8397063d0d3e1f88759069d2bae2b58aeaa2cb28ec3998a42a2c31fe40de4aeb8aaa157c575441385ce104a8a6c8a51075452e8e989b503b22662898c65d0e911dc61e4804500921dc2888d111139d303e2aa855f181d44be8d381db03aa26aa895c73318b1447e50082bb13d539967bf9024929f0e044a74297852e0a4c73251158abe29a2888c9c70576272275acd7d04d63ad2884c56b2211441e88381d303ba273a884c55f15a5441e4c781d513310c6e18d87231587306c561510386c6265a87fc365144522460088890a1f718dc316876085330f8c0c88298a1eb17a408d81c0a1df18dc312874e99370fdc64d435581261a8c1aa48bb81c6045c2ae83e3117543961f18212a1c346e48bf9186a1b71754810879aa1af05ac3f387e9107a1fbc197838918ed3e9639b8fa4a19b1574831c1171177249c109432da0c622ea14ccf7f107a21240dc8299065943263a986db0f452f660c98bd8a1830f1486e50bf878a45da5ecc5dd17b122d61f088b4a17b0fac82250bb8dd61d82859c3c516510bce1bb837d05e503167ce80c50c7542c60318140a123196c105508981b20eaa843c01905da43fa61ec1ff1879327e1fb819307a63edc64f5085814603d40d5434786860e1206cc34701b1418e87483c521020fdc2fb81c7068602ec05a819301b20eac16c8088a0c300e48374ca9801232a282fc009000e031a82dc5f30f5121ce7d188730b6520b683c87a6818b20b400e80c4993706547db8c9a81b3036439582f2a0ab0b94672c3e119c941461db9050a07346dc0759039238d41462e1911ea09f0e0c8ba40a58bb603d4052430182420c02822c37d1211260e2fa8982a087190445d503f811e3f2281ec2e51f490c161d7830684c7098c18240a5814a06b281cd1d501850a3e147832c930316a44c0503781ce213245ac7fd108222d281ac383232140663fd8ffd849e0ed43e048bb878a22ea45ac2e506ba22d27fac45d21ad0ee61dc87929fe30e0c2074fe990660c1a7ebc009003204327e7c3e506ee102a7e5c35b112532c600d80151961251e3dd89469f7f0f441d54127842e0dec0934fb184020a12238c47112793eae14086910cb61b3a7d2c3b719be33aa7cec01b002a0312793c3f7032a3edc793879c9f33006400980c88c2b0f0c30a4f9586ba0cba793c6b718dd39ce1f58e729b7f0f0c16c90dc92bb15744ae4ce781c60edc0c78ce7060a163c6df4f1d9f9a17fa673c3b701c6339c2ff434f85de0d3a78dc2cd042e0fb47e14f198032002c056410587a20412782cfab19d5337e0748cde814f) (ReplayFast.packedGroup 6 0x46490f513981c605aa886d02308de02e425f9136a18b23cc3dc88f69f3f170c39b8f9e865717741e9918717220caa836c3d10d861e62825c3d122710cae361832a9f5b33ac61685049e7f0aec798c24f126f02e449b4f118982460a787c4fd1be53b562ea8eb98d86466a709c6e705651b8636186e09b3f1b0c8c34d7987a606ca6b8c3f7238934fe2ea852499f70b941af875519c924be0c985dd1f45240647f892f03ae2402644c31f03020c62626c713016925ce46988ed20462372251c6330c4a105c20a84a3094a09e4368496983b20394902491d8f7225a217fc0c9017505f60be82ff120b136c30948ff91fe24140e5891c91ff07440e688fe8a3f173c20b84190a3d259600b800f20da000a4afc4c111d125262e791549287064c2e89148922317b42a048ab91c61ed447d451f832a147a17fd1450b9e0bfa350c6a112e61a944a446a18d3e1a844a1481589aa239217fc8fb0f5a23da17ec5ed0a8505f60be88e4858b0fa486241f79dea3acc1358d7882fb205417f817d189a18940fb862d047e22ac17e84370d1a1bbc38a8711047208c43c38eb91daa3b947878f1104ce193414a82c4902b05f462682fd082a1e1c781417d85fa10540be87831e5905f60fb8437002e003c0be807e85870994161910c8ad30f9c825417d85fa10fc0be88151e1905f617e843f03ee05f470c84fb03ee05f445582fd0706257c488856912c920563c382fc85ff0bf417f8815087e10e47a342ff915607dc120823f05fd313612081f6930f0ff41ff8e6891570bf40fb88ab047609044c3843f1de6100474a4987882a3ba42008e8292ff233c0e688d292e317c44b7c5d10c1d244620a841903c122ae17e81f71156244411f893f9dca100473c4911882a3c3421f8f0291570ff41ff88ab122210fc74a4911882a3a0a455c23f1cd1205620a8f2d088a3ca2326c26700d9147e2f885b28a33167c7bb42fd83ee10dc00b800f05fa3c2c03f82411ea21054316817707020dec0be87770ed63d5c7ac90ef1912204217ec1f705fa0ae41ac83fd05ff103c47142fd9de208fc17e42c391560b0a17ec7851ea10b2e1e19170845309946cf41f783ee1054488897912e2313438c871112fe0b2c4c38237045220541fe86ef1dbe3d5402a866c859725c420a891112f2313438c897f0e2a1bbc0fb802b05fe08bc40a83fd05fa146432682cb1ea5146620a891112f20bfc117881505fa25c4626871912fe0ff401587150dde07dc79f86470597099c16581fa85ff24444b8841512f2313438c897f0e221c540fb84151e563b7c7a98f5500aa099c67d8fac85fb0bd44b88415122225e4626871912fe1c4438a86ef03ee147c21b835907fa0bfc17e851912de3d4c7aa878f0d1e191228cc6250c6e10547a18e131e7e1d3c28c874b04ce466c3ce83d1127d313620a8911246225e24c3c1f71d8125fe0fb8ef0926b045408c8934902b3c2c0fbc415122225e421b862d0c4a1a3420a81f70f0e484a0fbc911088210544b889790e223cc438c8ee90e2a1bbc20a84411e5e1a3c3128637045e08dc3bc8ed71d763ccc02a826703ee20547d64979a37e112c2208f2c922334fc4b8851f082e10644888d31130e1c542b485590ac625fc4bc85d50f3a0e74451c5f30b651916322803704ce228c6b84987882a44fa488c51f2382261c3d889650a3e34c42b6878712220e0c690497192e231328e0c5691a6134fe20a84370c5a189490891c10d1a34fa908c6250c5a10dc90884151a4d44fe6938961887e34ca28fd13f0a3e25c44b08415089611047418f2d02ca1c64774840111c63fc446549619a26105428f8971227e349c21f8d330e32347c2008711203a15642b18960a27f147c20a84370c5a189489f8d27242310fc3468d32a27f147c20a84370c5a189422584410d1a3cb2495c8f711f61a8446c451f925631347498d31082a3cac8df84370c4a003c31b8419003a44fc38a871909b23d4c778840111d2238c20e848308c223bc6c892110b96147c05681030e9544fe89f85cd229125864af911b12c1313669884151e8a10f4795492b882a24ac62651d18b9a4742918c4370c5a1894346497192e210549185233888634ba918cd27087234ba4b8c44112e145be17383c922dd36de1688db6a45f0fcc0e3522d8fe221e42814e8b89023a2a908c415083248428a4c5ef1f4525c620a84471e5125be31286370e9625bc03584150882484c3bd8f5692df25c43d7896e914f19dc3878ffe8d4f187c31486d286530ca414a821083ef191c4538ff70d4e07dc3c782f50e9532262748c89229148a60bb8c46a3eb0f148c6515d8be2183a717d1f51a3d242e23f890a8bfb38c42fe8e2e8a5738b42958e9c89fb13f46f684f91bf113f627e84fb1d1d148628f915d0a41365e3238d708c7f173c31f488b89ce222c426489d804e22744d24d83a20e269451f81d113b535de8a589a5147e075c4e04d6181a605d40a246198f2218626a3d12f13b628fc0e689c099f73e24036463f878e1e6a02cc4d90e2202c46c98d9709b202c467d84d9016248b4388870d0e26136c377863f00b236546a380b12451351e058805d1a8e363c6b084011aee1e146c1522b9b7a448e01e82449aef01740c1807f046a00246b780c904ce0a3403682c591560b126b8c267162d351e7fc803f086210bc915807f0cba)) (q (ReplayFast.packedGroup 6 0x25162e7860e924f07441ee81bd924e06f24a1c3cd0f3524ce2f785cf0f4e23fc3d4492fa3f2408a496c5d1228924ae2e180e91f5924a608b8c6284eb09d413e83aa923b020c020800e922b3e14489c397036124062e785f107a63ddc88791d503ca071c041800e91ff19dc3ce8691022123ee1288fc3072e0a0a47bc5ed21f119ae2f291610c090ca6335832891e7104c3b048ef8d26021c23b400f801e3e1a476c00f130503c600780f091d3003c8c548e5801e436a098c00f02610496007812491c7003c81c47db801e1f6a188c00f0621030e00780c291bb003c4a2461b801e186a3e9c00f0fa52366007917a91a7003c494429d801e0a72467c00f22f11b6600786d88ee7003c3b94453801e114a09cc00f0271232e00791cc8d63003c35848c3801e472a079c00f01e522ae00791569127003c833488f801e4082414c00f111d044600781108c77003c31d4023801e008a40ccf931469205601f842e900f00ec02f817100fd1cfe8d8913d17bd1a86274856f0a39068607281a08c67003c143828301063fca316c3bf0126230a20ac3a507360c5a204c2651051080e7f18ebe82fb003c32d892880a3003c0288002803b002c40c4017801e0d3c3ed400f8d4205f400b8577001e17bc3164017881218cc2048017003a250c47f401d801e02d200bc17d001e005c00e85ef040618244768415016a031a101c00f04064522368c5ef0f451a8620486328c6f40c42c1463391e625dc48e462d8f521e8c1f890fa8c4b0fc43d445db877e069a14bc0b7052d16ee5c790808b1317dc80d458787d6470214bc29718a115861f4921c8a3f0b7c5ac4409881223cc4bb84092189143e1b884d28347037c0d144af877631da190c321075512961f587a489370f1c7e744178892349a20ac00f1d2236cc2578e9888134074007c40911e6250c007402187de071a007c40911e6003c01084d923a21b1420a84170b9a331c252400f8936003c474449b80421024479817d0c12181c38989651f45003e010849b0596102447988cf0a3e172c28786330c4a003c00e80b30dae189431b874911f6236447780930d4a1ccc6d2451f8812437c479450f80421024479849b08c20f1c38790dc8937126c47144a387fa39fa24dc0210db6005c00e84a309361b9c06480bb11d22374476897311a611bc3ff80b90bd645aa24dc49b0947008400b801d12fe1b9c17f449b881223cc0be802111d2233c37383b311da12f4472857f0af2232c4778c770f621fb447d8f7f0a3e25ca20cc89323dd10264bb8020880f15844b4403388fe11f46b340218042256401084bb080e47448dd8032880f008447b895f11d900ce31986250d3a1b3c2e684a300024522010d171115600840198e85128617bc20384090b9a182420c8f488813003c00e80ab0b0d101e2e79211073a1e72019c8ab0c66189436880211d0a00cc90840218812101c45591710c66189420b8415198e008486285ef08c2451c3698fdd0a1d00866638021093618cc31286d10bde161c2e6860908323a8a2c3c6330c4a1b4420b84150b75008631986250da2331c1f58021001e105c20a92250b0e23cc2f785890b773e8c255841919dd162631986250da2331c2e686090832366c70f819d119d1066350898b12961a8c4ba4409881245c4319862d0b1210642ea919b0d3a3f4c000450f802e003c8df807f0a1e20522c4c8ab0c6618943688d3f11e6172c8a4892b19dd161e31b91830e7e10a4465449b9a7e23ca204c5ef2189101e45591710c66189420b84151286126c203917f0bb61b442f991b91202160c40390ee880f250c1e283eb115645c4007801d080e10242c480af0356060420544099286064c2eb81af1f4617cc2c34407878a064c1f588ab0c66007420383ab04ba16ec7dd801d0c6622ac12e82a701760a8c4a188f3078a45c42a585831c2617cc49783eb205210241be87af122916ee4a188f3003a18cc455819307d60f1420383ab04ba0a9c05d8933054645c400780af0c4a1b4c2a585d7035e15c40d98e1301be42fc204918706b216ec30288990fd6244c496816a880f101c319862d1fa70b4c376440787d6008431b82f3080d126e4a188f309c23f4c24d91871a7f1ee43d7898a915722ac69f83eb0c6618b437682cf1fbd34fe45589431d09245e8dc89018a2e46da47fc8ff1202245a455c8ab0c6618b4376801d001e02b48f28d3ea423173c8a451e584a20fd43198625004218dc1e182cf12ca0a1c1d586cf05e64702742c91d11e534fe47187bb11ed22ae47b81050c6618b4376912911552a9e74291e51d45143e21b862d0c4a10542ec8fa30d1a2a9c6764419882e105420c85110a1e34fa902c3bb04d206921aac3bb06a947061e384088ad30b3c2b451bf8c66189420b8415198e129425385d90da1460e46781cf11a5244e3dc8912880f0f14203517191ee05f43dc88f292b345c4479491d8f7a247249ac5bd10e124b649a8959022e24b28b8c97711ee131c4764e1391a6074c4654c7f98ee039463f497d87ea384a4bbc7bd22e121c60ec88708ff31fe4811495b8736453a4abc6c1230d24e62fb83f7199222822ddc5bb0b7225d2499c5e30bca24ca48ac977122a256c4ab897d1272178c0738f9aa2e3238c1f587af16ee23ea438c60510e219223fcc7f90c09176e0c985db1f4545561a1840ea27f) (ReplayFast.packedGroup 6 0x36944684627818a348c4c491768c1b23d40628fcb12190c4e01688df11ea003400d831301f23f9425080af232a2432250c8f512a50c4e47a895311ea24340c9800d002a007c31c801b0ba217bc8ca892d0d9615dc62542ff91c223240e888d083e30f4c06285dd1f96006c360891881671744306402d805a031405983c3238e1a7400081f0805b00b406281eb11e2238472f8fcb05fe00c446688d512f646546da88e716fa236a17fc0c51cbe3f2c6b9402d818a0bfc0168fcb01662382016c2ff018a189c00681ef002a007c31c81eb11c202cc4b183c3005a097c1418cdb094211e424f8d5f07060ddc1be8925020e1d2c21b88fd0a46149418985790b4e051490b889c91fb189c31c874b001a007c08381eb11fa25546fe80e11c29357e17f88e1018a103a17fc3f91f1e402446882ff0061259e2e5858492c703140f781eb21a602ca4a3c3cd0e9d240e0e890248c6b0ebc481462f8c5e259c3dc8962806700cc6af462f8f7a18d431786270c72251a5bec09316fa146a745caa700663a2a7eec5cb21010bfe00a801b11ae0bfa6d7c3c90825350e2f88db5114123e626c861091eb064c1e281f08d9b0fd47ee40c58d9a23d406287ad11f11b3616f88e11cbe031631a862f0c4e18e400d803105aa0b7c16d88db11aa3fcc46880c5065623343668f8f1b4a00c40f58d431b5e024c36088e691bf189c31c82b5230a237a478c8f10f7a23826d2c0b911d524366d2890d12c532061008c80a1db448c12545198a32071a4b9c17912e51f866cb82670fc116762e2846f0b39404e043848f2025436e8db91b90a2e1242862c2d11f6942fe1e991dea10f19443278796a10315e426d860a9f4710c42198495892a122c7cfc5090b6531be00580070289246e48d8c6e9d473f2c7d14b5987c22d620d0c5c3034118b62e3862c991b03a47cf4c79887648ca4a6c2bd191923de2b788f692033a8c48048ef83ae31e2350c5cb0d410cf6328833c8c370e8430d4493892623ba1c4cc551299026e1c4809aa0cf065c8434c6f832a31ba025d16d00950be61b282f892bb0d944ae4cf1877e33c2832c49d2311403e1f290be9e4f0f4479349838be6403c4c18974a07f17cc4ba87a6a07b17cc81cc3c707d625de4bb901a9f973f2c01850099cbe23827e5c3d1201107c60f781f11f6f0fac1d5496b87ea0eaa4a9cfb712a61eb44b54fb792a6259a481c3dd1f961df2018c8f500621eec470403191ea00c43dc88f08063240c46883c7207223348a383eb119200c47db50399d460fac47087bb11e9408634e9186860b0d6c1728304a0131b0c8e34ff3802a006c17f498983da07bc4c446e187a21b82366c00d003602ac66d82db0d993f8e18a83849fbb17bc3d44fd38a124172481c195120526261fa8988862f0f2418b4fad83da003400a81eb09b601fc3898711048d3ade144871705011bf604986fc9cbf1ec447c4e1389ce24aa631cc631141356e2ba861292f725ec6ad82671ab9382615d84029237065448d4b5982362d626bfc5d91cbd262637382ae930b159c90f49538f622622492c62f0c4e07b4006801503d601fc346824692370fdc7db490d8f7a1ec44c248fd923623f4486491b923624944a94d798bba35e2691c8e111aa0b0447a40b387d602ca46fc74f237102ce00681ef002a07c400d88df078e3a8c1d5800100061a7420880b291bf189c31c88df11aa348c1e083c50e9600340f5801b1afe1e4447c4d7f815609aa6b9c00d003602aa691c1ef03e2348c1d54d019afe0674702426b9a0209ac1348eb69a0335cc1338d7e92ab255439a8e1291bf00047db83c50782103c313800d003e18e40f5801b0156233446f88d507064194464874b1a02038c6aa8dfd04ca38126f2cea10eee3a92691c00d002a006c0c980ab0005340647c873511bd1b3636683d1238d240e1f483c71f6d23f648180e911f9056e08b8de4828f051c0ad816502ce34020a3c1471a4605646824147828e055c704402d878600340f781eb00360b7401691c6924b038c4924fa38c6a189c05483cf0d9e471a7cac731060d32c61fa8cb09f27154c89f491b81ca039c48d49278bd2045c4934f918aca31fa7c7c8e1039a23327c3c5cf22b91b8616886e09d47064c1e98fb693131eec4c44db58bde33226d7cdaf04d636d24bdc26b04d239524aac9550e6e25ea742c3970699384e39989529b4b1ef43d7896a9b370b947ca4d678d5e359c3d4859f0b521e741cd869a9acf0e5c1d0879d0b461a6a69fc7d32011331e3ad894a85670d6c81e417d87da09441598193079e0eac17682ef02fa02740518022996713048a04ae980f207fc12144cf899e468452744cf899e130c532469fa44627ac4fa869f13ed2b962fc8ae515d22b9a572c4c7099a2b9243dc87b108532164ea84bf13a5318e1598cb3018502b60088007015931461f485f118aa486423d8195078e11847ed840b04e60c825efc11b06be1d541f08f8e96b315446424597890e165c281498b87e607924c1c2591f21003e1f9800e92ff194441d43e787ce0b4c7be497791fe1e9a4b4c3c50ba2443c4b48f7692eb1d6c3ab863a92e7311c0058dbc92d3486448e847a92cb1534273860521da1412325c7fb10ce40fc325417d84a20ab47da817d0501257e2b3836d243d25662f783eb0f4d252e2f987a2801f17c40f2800f038d))) (q (q (ReplayFast.packedGroup 6 0x26fc85780bb0f6e29d4476d1b711563f22453c6fd1b8229d237ec3eb1fb5192e30688ec8a4f192c81e8a731b6a281c29386fd147a1ec453a88a7137e461c38b91ba914f1bf451e8a2d13e20ec43d88a750c9640f45398db5140e0f6c29382b90bde43141cb83cd212e1e9c50d88a70dc61b7c1b48f9d08063c1453446fd8c9640f45398db5140e149c15c85ef07d640744ac80c505ba1b6c4538a7514c227c479889d9196241e44df8af10dfa295a81ec64b0f5a1eec53a8853818a28f2293c52713e228b44298a3c945b192c3d887bb14ea44ec53948538a4e39cc4f845278c96149c4df90c1147a1ec41ed83b1057629d464f83d313b223f45168363080641ac42845278c960eec2938a3d0f621eec1ed82bb14ea29cc86283cd212e286c37186df06d20ba42018a5710a61b043f78f9d2079431632587b114ea173c3dd8a7317221e7452b869d16f9149e146864b0bde0fac80e8959018a1b6c33b8a750f5a29cc530852714361cd486289d9243241e42078af1200a295c0498d6aa18b17241279023126e1fec3f788bd240a0ee2147c7fb0ffa1f04420828ea10317ac862503f8d4a2df2325ca71207e370453a9081020a295c538864b23ae26fc1f587b914e63ae416e906d14c2167c2ea85870bc612fc3d387a914d219dc36f855f03e2204450d837910e2268a862c6dd0172408c7f78cb2a10329c44f8903f14e2192c8eb89bf1b8229d43dc8a7323fa295c530851b0d7212fc2f187ef0d3a225c8cd86050baa4452325ca710c9640fe3de8a3c8c9729c46e08a75193e27648c3869d14c21ee453991fd14ae192c81f4dc18f5e29c217dc2f705f637049028792916b22d48124c51801613d22ddc5f107d20f1c62885bb128941e62e684d921a132c61e280bb0bee0fdc0ca82cb203647cc1968bef01120c3465848dd98ce237433b893d05160b9c65c506b9efe408c530503fa046333c503503d99d629a281cd0090f6229d2804c5f71f1a0fdc62a80bb032a03142e78829147a425c87490090cee32e445280c901161b62804c8d71fe71eec5394fe78be613a42ea87970f3a1d041cb839d1192476c3d44fd78cba10b27e5c3c70d953eb634287209f431aec9004f9d8baa04443cb4f8f8baa1e6c3cb83990d8e1ad4317889b20d618e2672c1cd19c93a8e277872e9d1707348114d678dbe359a72fc0e306d63e826d2c079060201d40114c45988a05aa6b9d18723721abc0888d5f8dc6331a69fc5f5058a0fa47e491b71156071a691c3f30186070a04dc09b065d336e2ea88cc81e703cc8674cbf8dce3c6a658c3f70bee2bc49104c63822642ba62ec3f72089085630385d1042a30bc0c9901d20261442624c1cb042530ae1f28cbe97bb1ccc3164ad787ca2b5a5ecc53d12b123e62e685ed11f11f5e46c87d70f2d2c9e857853d21d12c462e6915c8f571eac3464abba36a46ea544c5cd0c1d1fd680b852e886310c4350400f879e1fd404e8f770146003a4c4c75302d1260e2e890df032617bc8dc91871f92472432b86af0e1a124c36c86d092f717440c985ed2372461c32b86af111e1b4437182ff03e240cc24984771fae35e24bbc42d22da19743cb497587460e74414496987ea20a2495c7371255258e2e180e5245a23ba1abc2a906ad140643a850092ab173c308495390fe21d2499c3c70b9e0fa490c85f10816183c0bd857518a124962bc860e923b0f4c414490d8b9a3f9a47fc3d311fb0fc441448f585b60804343824c91e315ac56848ed84a20e641768283218a010c01148eb8bfe31246cd48e986c60d941af8ab891cf479c62e40339d1600ca472c5d51195238e16681b691c317c409881c691bf1c547e048db8b9e23643ce8797072e0f3432e907921c5236624b916c801b0fac1e385d9001923561e781b091a3234446a8a8901d22b7246ac0e301ce2c9a468cb11157603945ee41ed8072017483781ed189d233e32b8693005900360068976919b003481c48cb801a40f2464c00d207d230e00689829157003448e489b801a34fa447c00d12e921ce00688fe801f00340074829801a24ca0bec00d02f91f6e00689688c6700343194017801a005a3e9c00d11d903c600680f08ee7003447446d9801a21ca365c00d11c91ac60068bd8826300340984125801a049231dc00d11c518e600687da8623003418840c3801a030a317c00d0fa5189e00688d88c1b00344674453801a1b621a4c00d0ee50c4e00684528273003409c42ff801a232a14ec00d0d6107c600688c281e7003407941ef801a22aa0f6c00d053907ae006889a8223003444740c5801a20a2018c00d022100b6006863a80470034011401f86921e6a00dca37137207344e940158a221612006c03105fe00b430685d10be207c4189801f0362184406281ed001a07bc00a81eb0036136c26c807f015e091c38a8282803f00b417f81f1062617c4062800d03de007c00d83970c4e3eb46314627805a0bfc250c5f118550c4e2e883f70be203140f681eb038e45745c78179048507c601684a1006300b48c3802d03e200c217fc02d06260bfa306c8f512190bfe47a80c503da07bc00a81eb0c1a174417f8627079e3a8c3fa828321be136c38a8c4f048d0bfe47a82ff018a18bc7ce8db111d6234405c88da8c5f0314658460d91ea0bfc062860d0c4e18e44c4862e8c733e7446d80c51b62) (ReplayFast.packedGroup 6 0x4424596906a97e3208c5e74b2d879a1d0c3cc48999332460c87480b50eb63ffc7f388990f72302a44cd109016a1b6c81485b90bc6181444a889910d61fac74380b705e2044c3dc8b2117e230441b28b2c95731ee481490e9016a2b64560875b0eae1b7c17f8f9d15a6208c55c83cd03e21e628c1c7bd23052c8e3d78b22a3131ee45b05183a20e389c8a546638f72300a03bc29500ed11d652986a513d906ae0d58a3684b711d412d4207840e198c01f8246821b04340428d78807b0914125803d00fd014612880508c97000432591f0a2ff02e48bdc7af14cd45e63d78a32a2ef1ebc506517188c63daa8b0c7af13bd39ce52f8a291376208c50b430b87860fac739830b0815455e8e48030808f36fc02351498f72296a8a0c6df127530e63d78c38a0e717542d94f0f995241ba743c5e322813456343802c9a1f1ee43d78af292770fac464456987ca400a177c3c320e60a0a167c79d0f3217548e4421f87be23aa028c21f05de01441d5417d859e15a410f817c8c971a7449d42ef85de08843254b6f8e6e2dba67fc5bd080d33ce3278cf28d5717cc35547d383fa10547d34543a0ea150a0b0cca907d217d40ca81c70fa6022c29c415f82be33fc68781611a2913fe7878eab09fe3a1a8a3c0ad189d011e0239101205244f43618d9f1fce43143de913f936a288c51d8823142144f63de8dc0980b1ebc60251238f5e2d8a88bcd67111e00b4371894a981b1ebc6064ddd8f06377288ac7af1779444e3d78bd6a207112c21f8d28a2031ef487fc7b9148143ee23780b9017d43be3de87b90f5e3072869c0b9147143462f98cc8a18b41b4861cd671abe07c2025c42d0cba012a633c5f507ee1e9c05a8c670dbe223a3b9c5d90ee5430631c88c2a1270e84450508b8cc20a12842c1290bea150a835cbc90a7a42ba81ecb19179a208c5f550399d063a542218d12827304e40508022809b01344de89a101c6286280fd01f098e12fc52d501f94ca133452950098bca178c4ea4ff393fa408c51c496b84a225aa7edd103133139ee1b690fe97930e1409e8e7a956f0f3c7bb46978d2e23a60458476827b04f44748bc8827b23a455b4135827a04d40114fa583fa0b6c7bc4ab786da0da455b4bc995820dac5e44bd1a1262f5c3998bd09f0b295425f8a5e983f307c4ce4f05939e224e3d889de8abf157c2b589a0827304e401140a39e8e31e4794409d813a028a09cc893203d028e05181388dc3094416686e09cfb00642789116987b00240868d788dc30f3c61e4345813a0d12140c1fd0dc1011e2fc80470502351c1658e6d98a6073c8ec430d8f722bfa140c047050239b416587b9061939b68278280996b1ebc3dc8a7a98a71ee44ee48ed8f5e1ee45b9430d93ba074c4d34289933a074c4e942818f7a1ebc3dc8a431b3e29020d5c4bf1471011e0ca85f5027632d41e780a9061a0fcc1288f85038e030447681390146314c0d5804705020a241d582d122264402186ccb5079e39b41f4840b065a17d41f481c7026631540ca8c5311262bc418692209cdb32d43de8e27993e37063d78a429b6f1ebc56d4cb59cfa35c48a54c518c5e035256fc7b916e12a9e89d85cf00b21c5c84b879c8e4f0eac39391b8868b028c01142b7868a0ada53ac72901b613d2539c6c90d6e00b2538d09d1bd529a636e8cb294c30fb48c9482385ca0d7c7d24345868a1cac65a408d87e609441e788230a32348c0618125011a3e1228cc11f01d6146252bccb9127906961db81a4947b017c0a44a2d815a41a250dc39715e1216634382d51b4a4782411c3cf2109205e37383f505a2094442c8db68c6318ac31886ed102d026e1ee8361022a06e43ff87fd1efe208c42088510135003e2e8800e940f18bc874443398a210ca019c033154d276616e914e937f408c60449a3a16a405480548ad8b9217fa429c1130f6f0f7c6cd409f8186027a320c8ad11e5149e57585831cd909ae08a866a82e7149c13587b7215e02ec47689bf0c82268c8048a7102e6076c51e46418a4e1edc13590af017623b44df81d903ae214c53841738c8205cc16e87b914e519064ec89a30a4e09ac05d87b7085228f40ed864088530fdc0ca83c70b1210a404490c321d127663db826b0a4e0764320cc9f137d09ae3208a3d1fe61edc293826b13b2190451e81cd137e461415a81d5130629c2320c7b713b205cc2938a07143629c40e78641137d286e3db914704d5281e3db826b140e451c5384a078f6e0f1c13589d90a4e073c3dc89bf14e6064c15a91851f9217748dc918707d6333c35d86af0e02007c3a747b794ea1ec451e81730f5a0b7c539426b93b2149c4d181d10396074c51e89bf14e208568928c2f0ba2064c2f7901d12b2437c4969013042a2b7c2d9417382e628f43db826b1fe51ede50387b702e640e451e426b84d61edc0b98a3d0a4e281c50d89d9039a26fc8c28982943705cc51e87b70a4e281c8de89bf039a40e44ec4a0784d61edc0b98a3d0a4e268c0e881d713b226fc1fb890093e301f48f0426b84d629d2453c3f31316071c08f80c284d705cc3d88a3c82e7103c1c185270f6e43741e08a1b081e39cc4f890c1137e031453a901d12b219dc1f585ef1346072c07189d90e6a11ec90c8c550c5a40141a18a57114a31bc0b990791f8e082c845826b1c4d1ede2938a71114e28f40ea81db13b2)) (q (ReplayFast.packedGroup 6 0x101c59d81d515562d243dc8ad8969317e46878b8911392cee20380bf0bf217cc1fa8aab008e2cec63087a71a1e1ba437584e1099202c46b187b924152ce63dc87bd15b12aae86880be951b2aac28d8a8c880f02fc20381d3220e009c8fa8c52880f02fc2fc85f307ea434463087a70dd21bac59c882f0992101a59cc0bf21a217e4270901f008e2ce465a8b890162358c04991d8967302fc8688c610dd617cc0238bfb1712336c6094b0b842e0922584c9ab0126271a099c4bf0265096612c82ae8d4f17748c386a7098d2ad620e8484880f1ee420388218f7a2d82203c1dd2052101c2f285b90f7a07742578c02880f17943dc84068ecb225444b8f7f0fde40942ff851b16f10a263f78288880f22547bf902514610b8e72e87651cb50a262ff851b167104ce2668b6a817f02fc20382e30512011c09985058f5e2972171c407017e0b8c5c48505196232d2282c0bf080e0b8c5c483c5008e17cc282899113521a94687901b21ba032c60f870f0e26442c6eb450583a64582171c0470bf2227409985050bf2227417182f38f5e26a2099c3eb0be6071c09982c5032a0f1c269901b0f4e02243ab82f307550b8e16280b707d617cc0e381130276065402381d9136626b41ef8365181a0f1c37e901b0f4e0ae436d80890ea6423c1d5882105c63f1254fc7b9153d1bd60e981d90f5e2c02282c99303b226ba203c0bf080e17cc1f590290f4e406c3ad850517561ee43d78bc3178a1b7c1358cdb09922e845e08823161114162f980bf080e16e437a88cb19b617745a48ab5008e15ac3408be3161614143dc8bc696171ee45854be3899a282a55ac7b915692d2637a80bf119617742f983eb0f4e1d6c3ab901b0dbe450417f8fa1008e02c40f586fd0e2600ca37ad177080f101c37a80be880f02fc2038b48972f1ee45f14b498be60fac3d3875b203640a451387b90f5e296c52e86df04d6336c2648a151667295441189b8880f101c05f48538f722e5a282c0e519fe06842c985910fe61fc443488790a09157e3d78b32880f17cc80d86db07d61e9c3ad87532052011c23a88cb19b617742af8c1310a6476480f809306aa146c53689a70fe61fc420380e510d221e42c985910a0b12245a4850490a717cc66d855f11961774023826b1ce6178c25f8bc90c0a225444b886b107a1fbc0af917d0a3602dc4c689b31362214c1784c358226366a609d029008e27944f789ad0f72208c4fa826b13c511d665a8bff22f62f248b08cb1181a1ae435284bf08ea26a2606c7af138911d6049851b0fe61fbc434889708ea300e2b5860488eb164c2f1848908ea299a5ffc7af13ed2cbe3dc8b2e97e71ee45f94bfd822a0d940de4b31897e13345984b498d3a2d22424c7af0f7230d2137c3bd0d4a1e3428d80930fda1fcc62c8849103e09ba5fdc7af0f722e6a5fcc4bf24052fc625f8934979317948864b158f5e2c525c4c5dd11951bd62da88cb0de92d26398920095fb2e943248b0a8a872d2457e8649153115062a1854096ff0dac89c4b459386146c4fa46818d0226ba59dc4cd134d2bde44a886b16fe057a4b2c7bd181907b60f690a68b3b1e342ce48f187ee350a2b8c5e10ae1057e25f8e86828f051c0af48e3876e397a470c3c922e5237e1f788e090e3193c46f482fa1de20ba3ccc04702e51cbe12888e28d630df43a6429986b60a622b8c5b712c913261e986b084d7359c1e684c703e216843cc86bb05fe223c39740bf8f7a02fc1358c05097e3032263c3cd03e21e6a135c0bf0be61324263826b03ba064c2ee8fc92372461c35d9117092640ca135c26b193e076458c84bf1635131e59d81d903a6131c64f8b5b099a2d82263cb21098e2c6a264c0bf15ee21c48148b8904d613245ad8bfd17d6389c2b584c3022a0d943fe8bf90fd605ac478857117fd23c607280e716322d145e644c9971240a426484bf16ba2fec4788bed204a04541b287fd0fd605ac5f88c070ae340c42b88bc897e303940738b1b179e2d1686191b896772b3c2668ad895ef02fc1fb8871193e359c46490290d763f9c5968af717fe12fc6034af795ee12fc81e4af796362fc45f64871817e12be2578c03097e302a257c4c7099a2ff2135cacf097e2b4205fc7bd017e12bc8c18bb3155e2d042dc902917520f8413540bf8f7a02fc2579123180a460c57b40bfa05221c41f19183095e02fc59d866317d615ac08a8c670cd52cee4389183095e2bde57b80be84d715ac1354af78ad616e481483e30bca19ac3028115112a3dfc6094871895e2d6c8c180bf20522d441ef85b90ad61ee41b28b611ace21c48dc91871b3e195c59d9117111e093c5c4873d129618145a283850e1a225417283b519aa335c42448718ad616e457b8b890c0a21c444b8b450fde431428d8b3a817f36dc56780bf152542068408ad0817f17cc2f285b90f722b646b38ad1204602e42378f7f017e22543ad87570c0a0bfc7ce91089c4f2b3c8128bea98cf16f48d48d731631304e5a8902317d92e262f185e516b92e1615d8aaa880f16e42034ab995722a1a5bdc51b0bfe2dea589cb85162512be3de84af1b8122663d78c12895f389c4cc918311322c645fe918b0bc616f42b5860510e2225c5e687ef18ce2e2481884af17fd462e44c8662880f024c203506b8f722eea44cd18307ee22646b3902921d223243ad86bb1f3a) (q (ReplayFast.packedGroup 6 0x5f66298aab02e6155c2dc85dd119a177c80f8605112a3dfc08b866b07c60f8432187b9016e0fac8c391b90cae0f4c0c98a31141605f436986950d22414c15b84a4826712fc61c4005818e157c00281dd2312031c55587b91642305425781170aae17940c885b90c0a24d4335889517aa0e44818884a800b00140ec81d30619001655580050f722aac09985d7070e12fc2f28b31043e40c428781bb0ff61fbc518851b16b2214a10fcbc5043d0e1e08b85570bca16e43358387138616e430288970fde133463b851b2062214a2ebcaab02661ee42f285b9166a2e6430e851b0fde225c5f486048267175c002cadf0f7204cc57f85570bc216e43028935112a225c5a687ef10ee40c400245d78f7216e42fc84d30f32175c25d811706b22cc410f903106e2160c0a185fc843f12fc10f87f10fd62da40718be48baf045c2ab85e50c0a19ac44b83e307c21fbc518837122522bf22afc0c7196913362dc8605112e1fbc49a851b170111d63d78b36843f133425f85b9166217fc5f241bba04a2fd20d0c7ef0f5e2f0a0afc0e30ccd031e55580c7032a17dc05a90e90db61d4c0d0855f193e087c0ec85fb0c0202ec8578b1f163602dc34b811302be21bc44181bb0a622c742729072843f157c06380b50dc61b7c46b90e90bee0fdc10f86c320da0f446018f9d0e4607ac3a78ac915e2197c75b8032843f2aac06381a10ad6157c64f90e90ea602d437186df11ae16e42f1876108ea0f342eb85e1043e12fc3028895112e20f43f78b7b16262f1c587421f976a2c6c5e7821f17d9178e2b585b90eb218bc17f8f9d165a175c2f085e3097e181444b87ef10ee2dec5878ba11639178e58d8bcf180e139c49545d79812178c45f455f818e06848748753016a1b6c2fb81951556157c0ec85fb0c0202ec85780b70d2e044c4b2895b02be21bc44181bb0a6213942d98b230bae22622afc0c7034202d436d85b90ad625942f184bf15ee18120d0caab196206840ec82cb064230320d0c0b50dc643a4555855f03420f1c395c76108eb02d436f88d721d20fdc0ca87230e5641b443d83aa83430be46588475034121ee12e882b18b111d605a86db11ae31b423a41a18aae16e42f08b0d0c0a225c3f781a10deb1ebc510455f85f2155c6588aab21d202d437186df0bee17e43ac862f0abe336c17f8583165a042c0268e168abf02d487487590dc6235c0ca8aab0abe0f0456488f28abf0be42ab85b90bc22c34302889510d632c405a86db11ae43a42af815f016e0bc41a184dd08eb16e423a917689bb0f0c4ec42f9955605ca063c5b9155617e40638173220e17842ab82f90356137430286f51992167c82588970fde31441e9838c8deb050c4be8e310c6e2c0226ecaab018e05cc2ab85e1220e16e40d58605112a3dfc7f989ce85f344f4063c5f9018e2274144c3c505be4372063c3eb155617e414483c50dea367c6b385dd23720be437380d505ae00c4339867b0e3e0abc15884dd04ae417c83d80c71af20174037900708cd0be61448d9f0bf22aac0b98557162a0be431b84150286273408c8e4c85f32c541448aab02e616e408689cd0aae17844e589c9190a0b941ef860510f60be258ac2891b3e2aac0b985b9022e2c54818841516a212fc7c28b5914512c5608b85b9021a2d4425f8a170ad333ec514410da30e1aec6b38d9f078a064c1f5889b0dc6419c7e582ff0ad20974004810c8deb0a248fa91610dea2aac58a817296a3155c2f086050cd622541f18f7f22e92c562ab85b9161a19ac1f191768deb2aac0b9811722c10a26144854385be1bf2144c3eb208a2aac0b982cb0aae17842dc9161022e2c3430285430cd60b5c1f086f505122c52586c4bf22f51b2e44d86e320ce1b2c17f90030efe30f412e4b01827a0e14714497d8232045c5a8421f8232087a3fcc4bf0ff1256e3d78c16917f2c7c5e98bf118111bd637a85570bc2150c30286e7112a225c7bf87ef1602190c05b897d117e256a2afc55f126a2c325d1d18d081e0e6c1a082ae961b1ebc5f345438aae17843028895112e3dfc3f785431602408c3d78b0d126a2e9a580c7af169e17fc58045438aae17842af8543126a31241f18ba28ecb1d943024c519ace314435d879c96db32e48fd400595fe00145b64c5991220bc2564c5f707ee2b2405d47b782321eda60fc2531b5e22425f4c4bf17d1212e2f085b91822139c425846f1815304e08c8117139910568dc8743230e064c1e084131ef61a54353870f11350c862fb83f718aa42bc05d8195078e16242698089064109c61388414980741b46b390e9016a19dc0f84be9899a30da5f1d06d1d72359c0f8859f0dc6406a5e3c1190eaa19246cd83df160d2f161ac84d297872fa43248b3697830dac50841a18c923032002c18f09ce31dc0d080e500092e8639b903696f319dc32046e18dc2030c397450388de28e21c6c9e70a3626d2002c503071a00125b4c55703a6395a3b2c4bf18110a2644b876505112d262ff8bcc8cc71ef43314aab955602fc8a44ab98f722da2203c1d9137102fe05f8aab203d02fe2038aab017e343c5a48c9f22961ef455c40bf955617e42708407169220bc2fa80bf07e643a464f81c71aee14f42b58e9e96d717548ee8fe696932aac05f8407196a0f1c5f74b3ba34a1ae212cc69704b211da203cb3b080e02fc8688a9e9677) (ReplayFast.packedGroup 6 0x184a287c99d095e199c2e58215203a0b2c28790de8ccf26742578667042a2684165898d1322241c85e89948ccf03144d444af934e0314257459b85ca03a42cd44b7991a30b48904485896e420c24243559332212c4d28355133a1ec433340159b6a0052333c6671b6a02d400a89a9227646ec287c50f00b1199e333894121b61f32333c9410ba2437c49684db0b0a1b243e6429f89ce199c14f48538bce46ca425c9a70f762662424c849170a2b62424c2bf057a2a923fbc7a90f4e409c33b893d0ec214dc8ed44a9879a20a2250c3e50dce2e8c06a435586aa128416584a1134a0d546da84a9133905860b089448d0b0f1c28f44a989520854287901d00b20b7c42444a9842a031428780b1203a17bc4ac90290dbe016431786130c22172c2c286851aca26344d4811d0fee23144c88777095109be127826e9093103c1be80c521ba437c1d685cb0d62042c425884910a62a8c55e80930d4a44aa429c18f0e6a37e40748aa915662b1c12783df04dd212e53f8a8115062a145478735049e0f7c172878d195622cc2544849818a437c55f8acb0b96208c57644a1894226623e7c3f102d21ea431387590eba1b7c68a8720894326941aa87cf0941209636d86248f9f44ec3e6c7b113511676401859c8f3f18bc0b4472b8d66223a250c9a506aa36d425046e18736095c48c46cb8e7a0bfa2f1d16d201a1c82250c9a506aa26744cc87b11332264c2f180b50dc61b7c00a8991094226a42e784c689430aec1ed898d132a0da41744015816a43a41fb81950bde1744250897109b62bc485780bb035a14f434b80148bc7264415d85e30162143c6ae89a9154e46ea2f1c98f149612ec2f1817313521b266b9897a8bc71b2c3ff8f7f0f8e21440be86c90bd2178c369c46f017212ca365c77d132e1b2618589a88ccf14c4443882486ab0d544d245df8b8e1a8c049851b22323c421aac505018a0d522ebccfb02e50d5628285d7134e199c3dd8acf155e2a941aa8a87193e177a333c7bb159e2a943518667150e171c28d80930fe621a47888ad08ccf0f4c4b446438b8e473a31bc2c11321175e4d385d70f762b3a30ec04d1bd518061e886c90ca21e7a2ffcf391eca110469e45fd92f2349a2f1cac506c62b422ebc50507a225a42e785d71e4e178a2fdc993057e26622f1c7bb0bbf420454945d78f762aba2c4c74d1d5d143e4c68093132114164d384af8f5a26a210ac9590bde40740c985d1185e08544b790df2026459a203c4070f621eb456c440795e61eec56d4391856e031c42442b78376031c55585f9021a0adc64f830b028613342ab8391080e105631b8e30880f031c0dd82b70616327c555810d099a0e440a18b008617461c35d8d9f0bba359c1e9819307e20cdc62886ca856f043418541c3a2d62212086c1bb018e2aac1f58cb102e612bc165810d18fa274c5138cfb1429043620a810c8377031c20380c70376198c0dd80c71556175c0e182b706430fdc2fb88d7244e42ba15bc30b155605cc2ab80c70bf2050c1c88e310c6e16220e1caab0376031c2eb81730aae17e41858d67038602d487488d701760c8437187591f3232a417f81071f3a160c15b41c383762aac06385d70bf20c2c6b381730aae16f428281170bbe070c1e690310c6e0cdc173850f1c61177e2ab85e10fda1fbc7bf889723de06ac30245d78f7a2c622c4c5bd099a155c2c4811908ea1ef45e645898f7a2faa15bc2b71be5143e84f801d068618bc8178c1a83871ef40e145058f7a2d6a266c7bd18010c2e06387bd180906ee063850f165e0be42ab8aab018e12bc2878505061617dc46685b521d2162433b8bf3114a32e43b081190e4606ec9008b9718da1b4a185c5f7119a16d466d830b099a2e5c2ff87f110f21ee45d08c308ad7045c0af450f9556031c28284af0b121b8c2fb8cdb078e17e42c1856b0abe143c4dc455f8e5643a2287c5f719b60c2c08582b71c2d141625780c7155617e40b984d30aae0d644dc85050c6e0dc40a183911c6114162ab85bd13a6045c0af8a14899b1ee461944af818e141223ac35d02bf057c2ff41bb837617fa1d2c58d0f990e4608c811716a50e1e0c9896b05da1b8219bcd67098e0a2e30f828a821b17741e98c5102190c866b380b521d21b8c186c7590c5e0bfc596430b879a1f3c2c4837121d21a643ae862f03e22cb432d8950856f038c0728be085171b8c44d4275868642ba10fccc50e8a1a5418c82751fd907761f087550449070e5a48b188377038c1b58666818f1ef406341a19f0205f61d883db1c1104ce36d8bc8818f1ee409980c7148104ce0028195018e0fa409983c702fa47cc8219187237246dc7e491d50cae41ec36981c30d2a0eac19b807082fb031c0be81d923b105f65558133000a031c19087b923b21e642ab85f719b61e6405a90e907d2065453684e71256237450f4133800a2aac09980f181e20f141f48195016a43a405d832d0cee022432040f1a3e60fa40ca85f7016a43a4857832d18aa19dc1a18c1f18de401418580f08267031c09981d90f7211d2099c7b9018e2aac0be81a10bc2155c2dc8bfb08ea146c3f78897026618120d0cc3b166a2e6435286b9186d05f6063901f155605cc2ab85e10b72181444b8aab000a0f0c05a90e90cee0fa40ca80c7034219041d2828a800b1ee406380050abe29040be81d318a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd400888d7054e0a8429482f500220a4c1e083f3032a02d487482a306a10bae175802c86e312ec81584ce852717e459c882f14fe0a4a153c2a10a520bd400883f3032a17e41b880b521d21bac05d82a70c820f34417437185ea00441f98f7c86a31bac32042a185ea00441a883c1231a0a82162c9bf14cd0a8617c8173196a0d441e082f500221764162879b07820fcc0ca840b054210321a8c35105ea235c008435182e617e44178a7f1555087e12a821f00210a5e2ce89d8843f42f48834011800a0954008821f07d60f0429480cb08160dc40a1910b207636aa10fc01107822b5c008821f099a32d210fc255000a14a40a18011043e045c2ab85f90829087e615821f099a23b210fc2972062087a14bc2b7018e2ae210fc5290bf2160c0a1855723fa38c408c87b916a900463de821f0022001412a8a9304bb1ebc56d9031061a2b4c5ac8ac0843f00443de8a87056d00468778b39002204143314011a1de09543b2800503b6087c17090310bf20a5c0088849037617642ab83f1079a14a42c1825d194e104c3ce892b0d6a16343d24297a06214a40a185f915d6160c718811702361ef4560425d8a5217e457585830a4e38c408b8848843f095405f401187e20b9c1e685290bf2149c64e85d5198a104c34a882b04ba36c4008801902820d44439892b052e0d0410f435185ce0dcc1a84765879a001412a81930bba02fc8dc91870e861cf43b283f108261f5434a8d7911360c543e847658a5217e4818858315d6050c71881170ec9198e06386628ecb046c51887bf158102fe3dc8820800b05cc3b2800508f246bc05f4765800a13343b29148937f130c52847658be6003465a44cd87822a32002c7bd099a16e45478a8303b609545af85e5000a1ebc60b82b520622c7c60781cf137e3dfc44a8764800b001456a44cd951e2a0c2664a8fa20209ac89e4a8395064402543cccd1b812a0e666913c93f302e4533432da0461fec3f792051e61076e4fc87af065a46bc19682551506076c0ea81cf177a0ad458341db96822d0c0ed8a8e95072a1c12a8aa515462a0c81887bd17722edc5ac830d17512a96543826b15052a8e3de8b4083bb046c0ee4a8f856a2bd2196ca8f065a2ab412a8b3f03a61ebc3dc8ba7174a2a868fe810c951f0cb43de8b9c865b42f41964a8d86fa0b7c8a7432d865a2a1e3de906a950b0b04550432d865a3334541c7bd22290cb63de8aaf018e2eca12ac2550f7a0cb450882cb08531ee450f432d865a09543de8a1108521bd2196c5f704aa1ef41968995142206ec00686f4865b09543de832d193e444a125d22b04952336654921486230914876909084ab0c441fb915b119a0c445418d7107920952541c7bd119a300c6e048cd86220fdc8ad87bd21fe1ef44668dc095030814893431198ba0c4226bc4d71f5924f65468ae6862317dc1fb87bd032a24f48a580bb215e315456483cb06223e642098aab028924f654185f707ee06542fc80bb215e315456488a11f322a0404582e1164a20bc1e68413028a2aac65785d92212334a12ac3f7032a02d4874893d0cee09543204a838abe44f2540c047183d29fe1e68c9a94d30f5404448cd879a359c4664a4b8aaa05ca149cc9f03750a465fc851a8373064408a828f03720a4c148919888330f7420c4089832a0fdc05a90e90176022485741f98dce07e2256c2e507be3ff425649d987c62b324d0c3ed0dce0d3c30d82ae933b3ffc30f8fc68833074420c496592d6259205ec399017903761cc80dc9327002c0038148931b349473f81571c150226044908892f71c3c05a496b92d6440c2ff496b887211142238d2c92cb34ac69d48378cee00b22d5c5a50b5620dc332495b98de42724a8c007020d20b614282870cbe0e84416455f861a0f3405a826b0dc6157a469c36d05d1230e3608d6717223e741cb86e30f4a19cc38d483f87323a12253d1c9072e2e1c25381eb0f4d0ed66b390e9016a19dc7ce4261876a20cc13087c08d53359c14586a8874b038c0b583a502bd10a621480ba8fcf42bc3a0c34321d10e961d287e6866b046c19a877c8a5f409445a8f9b0ff61d9c297458f822a0d944c2458da0ce33840a0452f9066238a1cac1170aba057a131c58d0a5d067e0c783d907620b9407190e90ea6366c475883f1082163c3f78833072a098c0cf473b8e823e3c35a86c70e7618e444d47d1879a21cc3ce88d320011f2e64687cb11651d063e88f8f1f3a1d04375889a8ee71dcc35a86c72182223c39e8ea28ee717648f487d10ee61d0c37588c28dbb02e436e90f5232e423a495c6b50d8e18ba479c6c70ee523762a9921e906f21cc3d3481f9916405c87a43059ace0354664859f006109b6182824f057620dc40f902104d923166b388c4919b09ac19b48c58ae6445c464888f0e762e32354cd671f3a044435d86a905fd06860d09022866f065405d83f721d202d44158b7884d7357c135430d9ace0cdc84f875d061922fe0ff810e91670edc6fd4737876e414439b8cde913341446168c8c8947226420084a2913339c41ff8ee690f721ec7e6905090f703a443d4885817229a207dc1cd19a23a2a076c0ed01f6008a43dc737060915ce2b9887989d22daa425c57321f11aa631786a88a1f139c2a8892a86ab269428783548ccf40744ac80590ccd058623d85ed199e173c0b046678a7a) (ReplayFast.packedGroup 6 0x6ae81187b914c9043665a80998356026417a810d078e02242fb8cdb23fa0f1c05a90e90cee235c658804705ba137483686c3200a20b478782f0821b06ac04c8cb1021a30340ec903505e504360d58099021a15845ff410d8356235c8bb8099196230348eb80b50dbe43a43a9824f037e1ab48bc82e507be0b7c7f882f3021a0d7423a88eb19ce05cc08981f312760bc434384d7119a091a0dfc1ab013232c460680b50dbe43a433b8aef2052281c3ac82f3044605cc08685e1053a24d425d82df0d0e1c820d5c09907d62ddc8b0809907d62ddc0d581cf03a6026417991a3181906ae0df8099035616ac8fe81d5132e263c55585d683ab026480481bf035647f417a81f903aa27544e689d31356208c4eb8ed50baa2cec4e341d585ea02640fc81d5051605cc667820c8517434446289fb135e208c502420d99f627ea0fccd67078e0fac2ee91b9230e06bc7ef91c90e1e00c425241d5813247f40fc81d502e507e604c91fd05ea247c46286db1ce62f245998a2683ab15a481187fd108215545ef85b9144d06fe04c8685035702640d582d722c2064404c81ab201245dc06581d507c606fc3fd87ef03f20bcc3248c0d078a147a0fcc7fb117a1fbc04c902902e60de485984dd181a475c5ff83b723ee146c16f81f90f1a0bec7fe41f98ff61fbc67591d71efe225417a8a5d14de10942aa82c50c0906ae04c917922c20a2c06a90d10ea605cc82a81ab06b208340fc428ba2c206448bc82e5013240241f5917701960f7c0ea81bf0ff60a2c30a8bff1ffa0e0c1af8c7085170264804917922c20fac67d81730be61e9c3a988b505e507568bf917683570b941f0833481330bd489e87bd0132065446b90e907ee327c0d5914b215e2b2457791c5022603640b98fbf13fa26d4511832f13cd06ae89e8099193e1ef451c89b5035628ec2ea84bf076a412c51b869d0d72279a0d5c50f104605cc06ed0291445026689e8d6705ea02641f8828b0b3a037489781d51f920f4c8c38d9f051a1c0480182fe81bb026481487bd227a1aa460781730516273c51d85b70a1e26d41e98957060a06ac39340998f7a44f417a89cf14461d948838099225e07547e4832b230a17748dc91871b3e021c8e482ff0b061c9406e85808ecb1ef44e78a2307c20b9467d81730f3243444f389fd139e064451c8ff3019602e43fd8c691ff907566b3910703aa44bc8c280d50bba0f4c8ab91b88a9b2734515854d144d0b3e83686c30e460b3c3b042af85160aba3a5c2d11f850abe10b837b055e268412b88588e4f178430288951efe3fca38bc3af197507564e481d513f91bce34b85b28d93002421746a78d8e1ad444745578aaa0a462de8290857b0f8415e447583b216f42ab84748a9b15342dc4663910a3fbc4ec463586d60e92147c77d023606441d7863506b60b941474475823211d231dc7710bc218143358895112e046c7bf87ef20462eac0ed8b05175a44845ba4519912a225c7bf87ef0efa146215ec2bd0db918a6371871e84db0ebc7e491b7011e037c13644c38f1a1ce46dc42638bc2130c131866a8b7316e43fc45fd88de214c4328ab481db006407641878252061a076c38101da2382267c02b099d176646b882e870f0f3c1c345c38bd624ba2d6c9570d9116ae0a58aa08b4f170c63544d78d7a135a250c54b12d50b5e16b84a0821b052c086459d873a16aa145c6290515087e17a821e800b0bd400240c788f2031a0ddc14b03750a3e1ef828e832f065c73e445188a21f5a04dc1d1013515f686d8982898f11447d144258afa10948fb81a501be023c2ce881b0cae131a2cec57d103632dc2ccc4eb0e9508a61148eb504d235b2114cecd04523bf22cbc9cb039e26c22c6c86710ee165a2c1c9e703aa271a2c0c8a302e503760c8811b01b915c6172835f22c514665898bea898f16b47f044bf8d820ed220ac38308150cbe0c780dd87be0b942f0835f0aaa1d54256832f0b323f5204fc09f07e606548db85dd0c760f4c075891904ae1c9a04fc0a501ba047c04f812481bb0fcc69181c701d614642d380dc8823024c172835f0e6d0e46172835f0f950e3617287ca86ff40c4135858085f3186c34d42b78e4642ea158c3eb09a60dfc63e8026854f046c5144293879a0dfc67142818e2e461a12ec179215d086610c8248817f0e3451b401185ea004405f825d22522ce4140839084bb167405f82f500220a4c12e82b70cc509762fc8105105e1b1440b40bf817e0a9c15b825d099a0e4212ec2f5002202fc664859f01aa0a9c15b8293079a40c4182879d0f3619ec34e873105620be466787bd04b90ac637382b715562a5c5488a9b153a2a643de86b9097e2a4c53e857105ae037c1588d7920be41ea1c8c7bd1b6d0a9e05f8ccd227a02fc17a8cc3002102fe05f82a70722343a153c0bf05ea00441e682a705ce33041fa85ab20a62ce435381ba854f02fc555903115d60a4c17a8011054e1a9c8708b6c854f06ec1538a9f0bca2b9430288970fde1ee449e40bf996a0a4c17a80110bf20f3481884110bb2105435a84c70b1a167459c80bf0ee61bac2c18ea9113647ec0a186731c623a9c08a81170de62fda2cec2f507ce00422c6d0310ee62baa293c7070811133e02a887d03d1105630f862111e50d46609903a854f16f42dc8a8a854747ac2fe897912c10a8664a831c8527)) (q (ReplayFast.packedGroup 6 0x98e2958e9284ab09545a58733169d095639a8b6e84430fd4355875f06ad06ee0dd82208447174400f914302e508868b884631e421dd47ba41bb8e621da42318f6d0f023c8a04fc01f02e606ec105801f013e05ca057c087015d027e8c291b9230e195c2ee91c907a6415c0188fc9013e23244a583f51ffd087e24c90b48433259425082190bfe10f479e421988923cda04fc5f31ae6027a106c005147e27cc15d8a0883eb001450e8369147d0236827801f02e602340ddc5770bda25ba046c20b000a177482581bb0131007e046801f197a07d404691bd041707e40d541f5856a02320eeca5114de297420e854f1e5504ae2f888a681d71ddc7b640a58afe2412046c12b011a174400f8529032617bc1fa8db5125a438c36686110afe32e445286eb09be1b6434680a9014a123c239820b201603ac0bf81810432008a095c08d03ba007c04685d10a5217bc6da892d0c2215fc26f80a50bde17440c9830106f607d42d9848f08e6443c0118399025507d6180821706f60d3c27a408d800a287400f808d078a3eea046c0990f6202320e9c6e707ea0b54157409f8bba064c8dc91872392124c0e9408d803e07d4046809f0bb107d600289db14f228fc0fa8a2f17be210c4439185191629aa0fac00507a6177400f8c510375007e0fa821503ea46f4063801f14421ec450841f98f6202620fac01f01f207d43d891af013107d6002801f01f20ad453c41af800a276c5ac8a2e81f3001450e401f8a5206bc07c801e83b73b1c0e38397121d04ce2e885f12016286c7bb40f9823e03e200fc1330f62007a099c005026606bc6588a3e823f42bc08f80ba83b302a426f41d3a0660bfa08fc92d11e205d4041900a81f342bc08f83f7017617442f8819315e2228407c808b0b66248431884f4835f007c3d881af042a273c0d781d3003e07644f381db147607762bd892c83b706442e8878d0b82465486f8a370976136c51c86a50bfa28d20ecc1af0ba2007c1e780a91fca3ddc06f85e9032228ec51b84e70b82154428184c2835f026400289db035e0f140028a0914d6298c71c80b9103e28ba0eac7ad16c1074e0998215003e1eb45204133803e014600287ad14ed007e002801f02660bd4504857d1419007e028801f02660bd42e8919521be24b452e84db0af6294453789a320b21d3420e8f3280a3007c09982f50af9007e0028a79026601446cf8d67000a46e48c386570e6227cc1e985dd05ea064c8c28fc904da1d3c3808a2f07e2007a099c05102661eec53d4133826601440e7c00503771eec53b41ab800a29e2038c005141101460d5805103560f1471c81932372461c7e491b700e21f547db41ab94860264099c2f5018f3f248c291b9230e195c2ee81930bde46ec8e490570e9e132481990130da102660028a3e80a3001410a8a78808f09441f6900308a60b4412883ed20061d2c11080510c1a0a0a008c637134d001602387bd03a6001400889ce800b0014023c0112201009e0c88296800b026401380052096167c66481db07c616d40da80111b3e44bc02381730d8641b46b380c714960c340f881ab0dc6046c3d1866b0ce612ec38d4005800a43440b980d50ea6009c0638ccd20620c3452581ab07c2046c099860319063e12099c1ab02360f840639031234e06d40088133220e19aa002c0270022031c666903104d60c34002821f149606ac09986030f7a2d6451d4133818e40c48d382b5026506ae00887bd144504ce2f281b5002244bc30287bd0a31031e00880990f7a2842013d13d0023009c0638133056246bc0084133818e0f0404c8132804f009c65a413397de0952063c027013210a2013c027026606ac8fe81f9013226540638a148267009c8d791f5043d009e0e98099004e47f40dd81cf026600444ca4133804e074c09981cf81320ac42cb4133804e074c04c813302e6073c0ea81d9061a2f8c4f289c716b227ba0ecc0990596278a0eaced52062278a099d1fd03a6026413590d1123e285c4e58a150266076a0e7c02723fa073c12f81d3201202640ea830d0526076c2aa81d91356275414889d283b30f8c80481d91f0a139c0fa81dd145107d65ac854c83b3475c335863b054d075604c89b1142e15541488a14839f074c8048099206223144d88a17142a155c0b9402783a6073c01380110355074e04c88d704a9073e8d781ab81321bd20d2c67506a504361ad871681b327e450640998132440404c82f507d604340ca90e9016a19dc85780bb01b232d41e384d30dfa02241d58273008e4014900410d813204340d281ab22a239b20d5c1a52252026462981a5021a1ee43cc85e1020a02645058a5b0aaa16e453241a587d604342ce83c70132069424d8e6d0bba46e48c38f771f9201c41d586951c6a1c020d2c10d0132314c0d291d9171205cc0e781ab171205cc0e9822301321ee44d380c7022e0dac52d873b14da16dc5d080e71889074e1bc90b2839f2e240b983c707d6026420a8223035646e48c38657013217e43dc89a714ca282c063811706d6408c1f18a5b219a1ff435a80df0fd6220c44d8d7902da098c0fa8855093e01ac2328a4e834b0264629810d078e38d40d241bf94da208c51841ab8f7233ec51841a581322cf42de819b0bca02640d587fb1efe1fbc44a8ceb034a023c3dc8b4514da296c2ea8cdb0b520dc44658a4b0c09) (ReplayFast.packedGroup 6 0xd1c88d8a6c87330f1450f8173073228c45ac90bd14da29043a283ac87330e6450f43c5943e0e1c1008a1f07560eb63d88a7a86b70d6c82391bd134d0eae2e78942873308041f884a914f642f4182437186e20e1e85e8a4086e308041fc835b134e46f46b8904686b708040eb81d1138627741e5910f04e602ec45590ae86af0d6c5208201237a269c1ab890286b746bc4d3902506af17ac5324355a2da422a1a9c0e517b90d3e86c901c868f075c1d9895e8533172c492410d822a0744086829910a21654732432b85a60cac038433587d2260480e8827133a188419a432b86560b4c0628a0c86571eb419543358b9a17bc1f5819508f62bc465490df0c1e131c255432b85a60b7c50542e38d3e118409880c10d46080216ec11702322d5216bc09903a2015a144c3c505120a9e71a807085130a240d582a7018203c4070820307c21bf415c82df04022e2402d86dd02e50a9e144915103550a26144805081e332c43ed80f11a7e01440d540f182e6007c078415d931a057468b81591a0d05760ae81631bed089e1e28fce83eb089c15381f5061a082a153c1cf0131089e04c8363040503de173801f01ee0f2c24e82b502e61e2418d812f06a6089c0c2427da17e0f4c3ec8fc8848b123429c422189d2173c2f689751fce15cc2d98693111e212a002c00506a908460028ab0840700145174201800a29da098c00514b1049e0028a6a81c300144ed40c1800a27ca03dc0051381016e0028a6280af00144d24047800a293200bc005042e1cbc78d82cd008e32fc16b812700b610dc070807b018227c41aa8017050a091412390f70cae117422a813106863a7402b82e2826343dc32b8399044205cc098855d0eee3d5a098c35b1e5902f679e806d1d95015e74d8e8300ae37ba00bc2cd1e36038410b8047197e0b5c1008017026202f43ac863882630d0c0b484e081833c6c10b82cd008e32fc060407b9e36085c1668047197e01ec060ccf3054e0a1411b801680f71cbc78d82cd008e32fc16b821700b601ec07080c1079e09447d389f1209a041a060c0c111be1382070c2171e360b340238cbf00b601ec39780e1018204c485740e180b610dc09380471e360b3465f82d70786085c12f828d0646080c13e8241046a0a1487b865905ba03846b18ebf1cd6398c85586691f120842070c437065635747338e5508fe0382195c70714f60c163d88a4085bb396c7378ea11aca242c744427d84060dec10b8f1b059a011c65f82d70e5e0b74100834e83ff11a417f846480f707fc03d82dc8407085c0238f1b059a080c67980168407085c1668f1b048a080400b405b859a011c78d8cbf060a011c65f8f1b059a0b5c19a83c3042e016c13e824506f620bc814824280b7011c78d82cd042e0a141008347059a011c1428ff9024e0cd402d825107da080c639807e840740e40198a4480b70cd43978f1b024e011c1668cbf05ae0f3c1d6839904a23e9c12f81ff050a001410b90f70c9e091c03c835521da0d6401d806b0cb218f432b8025051a0c8c195822102e60d5c179820306e20e1c75d8b17101203341d581e900b639221d5cd751d9e149c76d43878a92108442b80cd06b63ac43f28e3686e3154c63f435b9c323d7402b8ec28407080c7c88b171012203c066885d06b610ec211847f1b250d6e7968e490fca3b5a1abcebf162e20240668e4b1e8e1f9476e432b848e00ec03c908d1d3a0cac748800506aa0bcc0718a1f06ae2e5473a43578e0e3a52195c32b1be237d43838de8866b32fc26f42dd85ba0a12182c67119e61a32093c0471e360b3465f812719e60a9c1428237042e005a093c0471e360b3465f82d7079e0f0c1cc82511f4e1cbc10b8305066a049c40c84e106ae0a1412390f70cae117422a807b06ba4134083852320b2013470e4357860a1cbc78d8cbf008e0b3416b8399066a049c270820103fe0d7410b834fa0520d6a19ac43709bd0c160238f1b059a32fc16b83cf07861cbc10b8305040207fc1ab8437066a3fe41a780a286af0e640938d7710320d5c1aec0c111bd0d5e10b835706b615d4851843486b71ba4317904d216202f21abc217069f08d400b4127824e478403e87b2866b00141828201008e3c6c1668cbf05ae0f3c1e18217066a0d541a3c37b002d0cd621b8334860b011c78d82cd197e0b5c1e783c304a23e9c397828521ee195c32c8304864b2c840e88afe860b085c122837b048e0c946bb85ef060a42bc84690e8866b0bcc0eb8a41099628da182cd77209a417c1828107086e1d4482c804d1bfa35547028e1512163882197c7b113890bce4db82f313710cae6a58de91bce10246fa4305a0be01fa17fc57921510bee0988fae84f71afc7d84047808e0fb41e782510326400c1668f1b0e5e18e41c39069040232043278324848717bc30989670c21011e65f8217008e09ec166872f20c2090c1bd83c9078620bc1498347215e28b2179c4bd1375011e3978083059a094417991d30d3a1afc000804685e70b3478d872f042e094404180ad1e3241bc491863303fe0b7687b864f048d0b5e1288fab1f690b462e88f97013d068e3a382e706e60814540831d075a068a162c5eb0cc50ac62ba85ed12190abe2b38bfc854f193c87b4297876643ac477429387ea438a148c397113d0a2e46b8ca88507042c30e42738ba21b92136c2bb1039))) (q (q (ReplayFast.packedGroup 6 0x351c24f82b301f108361e890e9180635c416741f183ea080c01081f1024e40c407c82e50182026403d83b3031e0f6446281730eaa339407088d7097e0ed4038820d0162118c34e897b18ae09b20f8c07b0132080c010828b0e62359c1bf82b301f207c462d849e86ff359c03d8d471ae217dc0b9837f072203e2145c0c1013201ec1018d7f0162118c43d828b01f10dfe1e6826b19920cda145c1f5070236343bb87791b12361c345837e81ab008406a84a1035603840dcc099193e01ec0a58d7704060d842af80bb215e0a2c07c83850371128625081aa894b3c7447144a1804203541e380e107d20b5e16f840c81ab008406a8543035508460da814b0512227206ac2030356035401041b98296066c0718a7081ab04541f080d50132052c10883e1036a0b5c038849f01f20e1417283af021a32840dc449fa06209ac09381af02e503560a581b505ae434406a817302861d4c58089292062049a107c119041d126e0458510826b04d476443a586d6287a1ccc32b081d03de1ba80f6870f0e1c1d283991a61053e24d8153029e37ba24dce2d02ae377a249c1531a0d11fe0858511223911d60e5856a88c704c4049807a88631154218445d9476075c4de44558d4201247c144379b223d4c2418f2a886b024c4f7443394ba10a63d88a36884b1a0c68a44218c1214e220bd0f30c1d10563a6810b009a416470642b5856a027a1e2c37322dd0eb678f8f15090236221d2c3870732111469943998892111c7a843879a5e3d142258f4686e316846d6435b829a39121abc397172509e62e78600814709e40518c79082d0cd67198d17029e37da192c32503ae072c5b043319e0e3c5c23f8d8a85ff0bfc7fc43058c5610ca141c7ad004109e60518f2d087a34ca073c7bb01cd098605c913713b109162d1866e8403214c28041b386d643320d3c5f112aa24cc26f419f92a63062073c7b116e500860d38a7b01ce27741008c9f13860fdc2548a1f033e14a42dd8a41004229b4287839103ae09820cfc1730402069c53d85cf01ce27742f88195033e290490c8933233625544a2824509bd067e0b981a714f6039c4ee819f134e06cc1d98279004229b407389dd03ae318c4c2419f840215dc0cf427981ce2774100836306da09865189135134d0086010819f8402069c53d85cf01ce45744ee40218402039c4ee85f10af615bc4d3817304c2067c0898119004228c2130c20101ce27740d38a7b0ade16ec520857b134e075c48b89c2833f08042bd89a701ce27740d38a7b0ade16ec520836d02e6152c2f8819f14620fbc48089c30f4e12a43a98a1f04430e942c5815e833f069c53d80e713ba067c0d9cc9f1385067e100857b134e039c4ee81a714f615bc2dd8a4106da173c793903113ea067c50f41a7860a42f450f87350366269c07389dd01e2270c07183bf0b92080490c847b00c6044c3c785f1044228c44718831107220d441e87c91182406c4ac88ad034e1e4c33b8753011e366c1ef8a0b054a44a44fa869f04d21734307853d1ac220446804221a17a287c39a81b3134e039c4ee80f11386038c1f4820124321e3c4ac8343081e102c15283c313ea18b419a8a5a837f446c0b941b381ce27741f481b322b6287a0d9c20101ce277489a8a31072605cc07889c307220ccc53640e7840206fc14180e7134e08040df81b304f229ec13085cd0b96296c1108a6c84f30d5c0df426184c205cc2f480e7134e08040df81b30bde256430787530a9615ec53684e7191a21d443f852c84c3039c4d382010bda15dc30781b30402172c0df80e7134e09fc53d8a6d0b9a296c110c907209e27d20dfc26102e6290407389a703660bd40da8201013e270c82387b114f640a411081be84c308042f78a4101ce269c0d981b5003e270c82387b10a1e29ec53685cf0661039e0738a7b060a09840b981170bd206cc100821512b2270c3a981cb0aba18d2130c20104c2290413c8283842a270a13cd029146204541f082611482039c53d81b30402072c2e488eb0ea62562130c0e7075906f60dc810c81cf052c0d982f504020d5c52081d106ce09e413081bd070a15bc073828284c309e4518811503660b941ad835714820d9c0e883dd075e052c0c881b502e6050c8f7841906e232443fd83d104c227d213cc1b306b60d5c520836703a20f7481490cd02e506f610085cf22a5039e1e981b306ae29041b381d107ba0ebc100827914da039c2b3896911fa0e645058a31037a04341728595037109e61e9837102e608042b78357148207440d9896911fa21e47f38949141628c425d810d04f22e0a1b8c357148206cc10091ef0ffa21045ef88fd14610d6e06f80e3236e270a1abc0c5040109fe2f68577128906ce50f81b504020f140d9837104fe29044ac8c2b0e4614ea13fc20107f20d6a0d9ca1f0366269c8d78a41075a080450f81b3134e46bc52083c50bde173c1e689690f3a1d143a188fd141629b45188b5906c605cc2bb860b097609e44fa81a114c909e610085ef020a1adc52d888f21f629920d9c3c5143e08041c389c30ba208541e58a4106da0e643d88a7b12d2461c3a2873d11fa282c5368a310ace2d641ab81730ffa3dfc3f5885102d605b40be80df00d627d40d9827904fe29cc33c8cc68733080408a8a3111fa0eb21c3c399070e04548148a30870f0e6450f83870402) (ReplayFast.packedGroup 6 0x291c02381071b6a0a0a083c16b0fda3dfc2f59025144a408c0838c2b173d01ee0b581070fda011c90c810d12b201ec0b7853d01ab184c26f856101a905be4ac8753203a0584121847b09761b6c05b9219022605cc2ae8c8f148d01ee80e86db12b21d4c23d80b72432044c2f885cd1512437c2a5853d097605cc6478bdb078230ac03d416b82c2266a083c16b0fe21fac0238107018a05ba083c16b020e1fc43f5804702c204344db85c90f5a2b84613836b0aba2dfc2b5811324322d920b7c04702c204344db8ae3185215745bf8113022e48645b3416b808e17b4083810d136e0edc3f8883502c240a451282e506be208c0b7816b11c60c1c5708add01be1eb42b790a309d23f8420f8ae282d7011c08689b7104605aa0b7ca2502c204344db800511c605ae39887350c7e446c6124107808e065c88d816102e6266c08689b701c605ac08383b70fe21f1441a87eb008e1cd41b5855d061205bc4ac81f300d61d4c3c5867d05be0ddc1264197808e0bd40b0810d021608340b5878f0e9a1cd46fc416b808e0bd43f887eb02c204340cb820d021605ac3a6873f1bf105ae17a8161021a042c023820d08c218fc1e3913b23fa173c35d86af23921d3c00280310e4a0dac0b5858503c602c46ab876d1aa105ae02383c708c2173c357803102c247f4002913b1222152c0b54197820e1a140cb416b82d605bc089806b02c247f4002810d03c602c40d74197808e172c08689b70fe21fac3f68f7f02c22b8c071836b032e17c490c8c870c1d065e0238b671b6a0a22083c2a7144a0b9408689b7076e0bd43f88835008e05841af8823020e08340e48c24820f0a9c512804705ea1fc441a87eb0fda20f40b0810d136e172c15d800501c6238c4ae87310c7e30a42f68f8308aa10c40838621032d0aee8fe84d920f2428c5b38bdf18510a9e51280470fe220d43f6883d02c204344db88230e6a238c0028add09b241e48518a9517be05ca0b0d1af02c20e4c3d980470aee09fc88d874d0e7e0a9a0b0c047057644d43d98379081e467c0b082f5206a2cac4ac901d0e9a1cfc3ae8e810f0a3ab434682d312d90aee0b09035008e289459580c5021a26dc0b9839118461eb461242a79d561e1c1c18e8082c346bc509410d802a28d410a8046802b1eec5278015232a011a00ac3f9008e05844db82d1000a0db417b802113fe00544e882bb054e284c1d7810d08322894174d02902e50a9e1fc804702c226dc1688021002a274415387b114a212742d6830b149205cc5ac8a2485770bdc4ff804700420aec4f4913b22b105868ac82f713fe0f6c0238021148a066c15383f90b9e44ec4f4816105760ba434e83690f3a0f34509437f83c6016214bc36d052d0cae2f787ce85ef011c6da82b4854f1ecc02383f9054e206415a919500290ad63dd8020854f011c3d98d7107f20b440b989b722b244d451283f709520ccc5098391149103ae15387790ec603aa153c2a71eea1db47b542a78ed61e0c7b84289977e408c61042758a6e161208fc11f0029083606f912511a1074e08c836111b907267ca863e83732c244e941af9a9633e40a98d48834f28ec7098a1082c326dc51a89e9148a2df44ff41318b52183a07cc4830902384206ac1e30ccd030623785c280f70fa483c85f1032a17345f787f680e317c40ca85cf243216ec7c3846102c21844210848d034d016e0e881d713550146144800d80b6035415387ad039206bc06a805100f606ac10685f3001a04c415a8dbf01a9016e03d81b900a203540d781c91b7e030410180f91046049c17280e107c2063c47281ab0f1a1eb401090d100b601c480c9022839340a40d7c0d507d601440dc80e100f606bc1ac827501f20d7c10186150182074c0d583810b0e00840e4832a83a70dac02b835f04060edc0c7878d0f5a00840e9805b00e2408c1f1824f0ff61f043f782f718c909d61ac80d507d624220d7c0d502e601440dc827501f20dfc8188127185606ba1bfc0d503561eb4153c4cd004109d60b980d500a206e4070807b04ea06ac2e487ad00420a9c1ca8056854f03840b98cfb04060de415381d300e10a9e02d80e1051a02e40658dc484eb014403d81b901c203541e38cfb040638e415388bb00ad0356028807b013203540b987bb0f62082c010820d061a1aa407c850f024d035604c902904161e3c3dd80d480a306e46a3889d00a206ac1c184d280a306e444e8d470706103c16f8050837309d40dc81f51aee0dfc73c41b995de06e20f8c7b1035506e613a809903e2073c02b81b9041507c613a80990f7607c4105437f84ea1f9c04c87b1059f1eec106427580f60b3c1bf90e904ea0df407c873521d21d4c3d6802111ae01c410183df05be3fc402b88e3106242bc41e8c3486ff0b3c1be837f03550e063549029024e143c0b9437f8dfa0f1c16c8088859f0fa41678dbb03550b3e1f4890900f61eb401084dd018243a43a988d700e217dc3c6818f01f20b3c7c690af0406044c87342cf81f21cd403d87ad0042137406085f711ae1e3c1f4805701c60dac31684150262174c20788a115e225ec62690f0856b016c2ef80c08393253402d405d8ba2402c7bb8c4f00ba0722145c5eb00b509b68578063017508360d580d581aa0084106903500ad083606a805703e30ad401081f120961754093906d0e6201ec04c8203041a)) (q (ReplayFast.packedGroup 6 0x4146df840689c30c0c26744dd8a6e229226dc5fb0041135e77b87911de9100e1b1840281530014054894089ab3bcc77484171de1134e1cb90c68997136c0064011802226621f6c3ed04a231ca264c38102e513166e88dcb082e374a261cd931b22105c6c744bf803e05ca25ec2b91fe1079e04381e6896b12d468942cf8d960b3a25cc79f0dbe189225bc8a51f810ade14982b70d9912d674a841d1d0512a68288fcd19e1079e24784768057090411784a9096a347c43880471d6600ac2108ed11dea3ba402a86471f7205ac0f38b16896b3bbc1c98d1e89531db477c44a592920032250c26913a9127e26c800c891315fc006447b81960324031921888db0fe44dc82d1000a07444e9446b801a1eec010913b088d0e2e1c5893688d30ccc22a41078396041a232c5eb06fe139c08d87f521e9118e2f3888a86a70d4c5064411a23629521a9ca05135e28041a989e087a7275c4ef89d313560d4c4e343bd877e0ef44d643b187621062175c62f05d50f462f7800c858b024c3528488857b1c8c41b41eb8cee07aa144c00d051205cc1628a37020a279c1e88c9b12d223f45c889cf13fa288c01082bd14710f461628a37001a0a240b984630b9e13dc2f7839707a60f3484b87950f4e26d4508905723921b6c44c8c8d03d6023c43a91bb095621ac25d8a3908da179c25842c5851205cc16283d3079a0f444da8a11096e279a162c00d051205cc414896911fa0fdc4fe8a23139e434c40f4289801a40a45118289136a031c1838c9f123a266401089cf07ea04544fe83bb146e0b1451c43bb95760032144c00d2052288c2e785ef051204144f383bb0c1e450c593899906aa273a144c00d2052118c2e785ef146e0a2487489cf0c1e00342e784f70aee15d400280f712ee015c07281cb1cee3f8c6f64289801a40a451184630b9e13dc391846505121e743a183d1142210444f344658e461d6c00689750b9e17bc46785b30a6e183a231c00d0b9e17bc3cb82cf23721e6c50889b5072e0f443d389e708c605cc81486a71446104451b4463801a173c3cd83d113ce17bc1cb87a7237226d41678a110f2e22641c88093144624ac51b4457878638e222ad0af016a43a405d82f70de5113e052800c889b13f427f444b96f21ea2224ce951d26105c74142fda286168417e44478f622972222c01b00ae09f613e89d6807f00fc220842e8887110c0e69164888709f439989c48883172c290443f8c260032098c5a3026110f60fa802088770b4400644398f62283200ac44f002910c622680148843110400a441d8886005220bc43f00290f1e2628014876b12f400a43af8ac600521d5c43d00290e5621d80148727111c00a43878ab600521c0c55900290dfe2a7801486cf112c00a435f889200521aec445002909be0c7826e81ab074406a429783ae0a5a195c2db0655074e0eb81d285c71a7417142618bd609821aac1cb0b1d009e2f58026866f0944370421988ae086203dc6f900f50c5685a835486130d744c543078b5a031e8de80c684f70b6c13d40ed802603b217bc53f14e90b3e1d5800c859312a40064089866e022212cc08b04b103e670f80f91a9d0b1e00989508577007484e42af81b2277a153c43900290a8e25c859309690a2e2b2801482bf072c07183e1022a057c2c5852e82bf0dac252815f0ece23aa144c79d128e1e5a13ec9bd039a28ea13bca23039a26ca134ca39039a26ea113c4d500190866002857b201901be23380e109aa01ba108c5ed082d08362df858c84172124542420386da2f020fcc193032a016e02d89cf039626d20fbc15902aa37820a0c05f188e0b240a04147831a051c00241f58cfe005207fc0ff002907ce10c846b002907c6265801483c72d8408b8c14839f120430b41c989da14920dec5cf001906ce7178014835f15745bf41ab858e00320cbc5f1001905be2ba800c82d707dc0b58d6f04ce36520b5c26504d23b1209ac5f1171e41c2028c47b00a1049e1f98096821b31bc82040ff9e122be478140f79cf63f6a070c469070e0052051c3311b0211f46c2409f88ca028c00a40998546005202bc41d00290036093809f01ee015c02881f50132027c09382e7001a0f2c0c9841307e203fc09a80df062a04340708d8307ba43343d88173035617747e48c7b04fa09dc3b986e0821b003464f810c826b014404c8135001903fe0288099001a03fc09ad1b703e103fe006816b0356327c0b581ab001a027c07f80df024e0fc40c983cb0826015c02881f5013203846c183dd219a3f240b980850ebe04d20b5c05103f103de07b800c82c314d42c88532824f043400685dd0406027c0b080f11f2e40c45c480e100ae049c0b9821116b1058604f800d0bba05847cb805682c3003410185dd02c2327c070416181320f6404f800d03a21274372812701be0a2c157409f80a20264086878f059e014404c81cf021a0144006809f06150436028820a81ab0b941ee8367075e06f2028c051044e003203dcfd1013d011e2b68015802a28d4023807b0f6601c406a8161021a294480e82430f5a008483c856106fd0356023807b0f660fa42fa921b01aa2f6454440d580f61ecc1f485f524362f6403d810d0f660fa42fa80d5243501ee02380c500f5041e07181b280f705ac03d810d136e041c4568a50820f42f4509407b808e031403d89d114a2) (q (ReplayFast.packedGroup 6 0x280481187ff0f8e0a8a0e1c681012603044f640dd937226bc06089ba8037003426c84bb01ba006c80e80c512b20b2c36d87530402172c88d8b2b228a05cc002854b0396045c4dc89af13761f740e1420189b2132c25d8201039640d4002426194a602e45004201937226bc4dd87dd138a26b44de80570b7e17ac23786a509090646273837f0401006e06e81b5001a13641068b2b04fa032c265801b0382064402b826120b21d346ea42619656132c46d8dca841b016c00241c184d202e44d781cd13f9064606e81b504fa06440e681c104d60cba0e0c1cd01ba09a4265817308ca09dc186832e8323132c00684d9036a037400d827d00ae09a406589b5039626640c8817308ca288c6e583752339064606e89b503962664265800d09b206d400d827d00ae032c2bb826b08860ebc6ed8fd71b9903760da800d019613640c884cb0976174449682150446152c00281d1146e28e44fe85eb017211bc1f182610796127483286e5036228ec06f808f00ae16fc243820d18ea21943fd8853038205cc08a80dc84c3003410a84d9146e28e423789fd0172088c00281b50196132c25d857d1422290c1308a3b1346015c39c874d1b9d098605c85ef223605cc2b8811714462094130427987f624fa039c46f00e5070e2f3816108de070a08fd195023d087614e821d0621099e2bf91950009095e338910483f715fc2bd919c809f0f041be8c4303fa479c027806883e7085400641e98a663d220f3c74d20b23c4a0edc5d10be2076a0d7c971001904ae03c812a819b19c4053c0170d1901b67a985011e5d01a616c912c802f003434380210f5a193c32883270d0e005c05640559a261084741402b80563d5a01bc179003a36f2015cd3708423cca00bc0170d0e407467a896c804b172c0064017801a005c012823d0caa194c32786510d0e0c9c75d8f331e5e099c37f879117363a0c17784011839005e117864f002e00ac7704017802e00ae01286870055005e00686550c9e005c76286511ec633bc02a803700d2009434386210c7a181c30483271d2e10040368f6112da0a3414982c31b2a079c2d98537114a0c8c1bb8373099e2f44181850d1c3501b637b866c806f1a2400b8421004a1954760864f048207cc326880d1152099c328806d1ead005e01282410caa193c328863d1a3234dc69a80370c9a203c42e80a71a6213e400b40a78482195468c80250c9e34d413386511a6e01a411e8687019a18240538d12819b01a4343868909c5029e84386ff0f2210045cd82ef183901b603686ff0c3101b634480690d0e216a034c025048214fc32a86530c9e3afc1988f491b2e20240668068802f108c00b800c80d334bc34486870c9e14fc32a82410ca60cc475f8025045e3b7462f806912da0a347a486ff0fc101a60d78f3a80571bfc0104025847a14fc777823d004a1954344802a804b195411e8eb3045e0904329864f0ca21a1c344861f0c4618f400686090c0e421c13c84d700d20a34012806d190209447bc912911f6020c155839d079e137c87185b308f2029c29b876106460dec18482fb0a9211fc2c28d1b09ee07a2034c687047a0034304908704f2181c4b687a9074616cc368862509b9009614684d70d12090411e822f001a182484382790c0e195475986530ca20a4c1fa852f08f20094034837b0aee2292034c6070c12187c311863d00d20c3c8348d1b23da064c2d985370ec2161419184f70a1a07a468e8eed1d9e138470041e9806e07a2034c6070c122c9c8168343071100961fa828d0caa08f4759822f0482194c32886890c3e188c31e80bb09a60ab418790dd0752095c0348d1b0b6614dc3b0832306f6161427b850d09da3ddc01180250a9207a6211885710be03343e181e903f63b4c1818dfe8a9334747338e3b02a62502297c6890d0e137a26bc6890d0e08f40068609210e09e4329864f126109e632a864f0ca218840f38cf302d6135c4fb402b80563bc209ac283015b14bc010406d89a6320200bc479045e08f4120853f0caa193c343868909be3afc2a4825f19e601b440480cd04f2153c777854d12da0fd4640801707860f241e784d3070a02b409a90688a9f1a24343853f047a152413c847909be172c77786890d0e11e426f86510ca609040e786550a7e3afc12f806d10120334117864f0a9a25b464083c920b1153669781af18be3b722a4c47909be193c3288f49064e11e434f41f383e634d229fc64f0ca21a2400683270a7e0f1c2a1c7ad14cd14fe34380208a6b1ec460845339e5e0eac69a452f8f76290a1c7c5eb120506be1d58f4a820f072c08b85e90aba041c071836b035e18d41c787e90ec63fa21d8c36d0761129e66688c3172235fc3608d67094d073e0e78f4c8a573dcc3c28f2489273d6c69a83671ea50cfe69a8f2f03e710847a94147828e40540f943319d7e0cfc01b8d28839f3ccc1d58d3681470cc40e780a2866b0cd42498157029a3432249c4931bc5112e22587a68a4f1eb47bd82df0041148602b8a3a8a3f3a4474a83951d050bae1738a8105d5146e2e8800c8a330dec47a4503870e0582280c4171eb50b162e3851b22320b12257c005001a465425744ff828622441f485f1114112be257800c841721241058aae895717bc2e6819507ee02d4874867708e216cc39485371f323ffc27a850915e212aa27ec005232a) (ReplayFast.packedGroup 6 0x474513919f06f202fc52e411d823a29740c78282823b003413f822302e60e444dc40a5801a047451b807114ba0294141411d814a0ad2063c447001a247406383f5000a280408e836123de3dfc428817d0401070e05289d3003600340e191bb14b9070e214818f87d6063c90e89ea831f003410a89b905be03141f58db5140202944e983e3003617bc127919106b229742e483bf0f1a003430886131efa172c2a58a1514aa41642cd40a5801a36d450083f721d2047c3a989b9031e083c51380a5146e01c416f8561243229742078f7d13d6044c3c68359095a2852052c00d1b6a28041078a2707be047c4dc80a5000a070c0b981e50821070e006811f13720ecc1078a27014a00140e181d314a9083e006811f1372029400290e91b6a280481481d702e628dc0e183db14aa079614b846b223d070e00690e90386289c3548a5d0852075e16f91552431070e00690e90ea636d450081190386222442287b7142a40c42668432838700342f78fdd0a0502960528a37001a070c22340a5801a070c05289eb07ee471425f89b9226a289c0b983c3235e2ca41998a1506b20e3452a40a5801a0fdc8e284bf137244d45138173014a28dc8d78333142a0e4452a40a594ba02943da8020814b003489a8a2707b20fe412f90af02260fdc0f280b7238a05cc2f88db521d2029459590cb14021d4c52987a914aa093c2f386db06fe0a7a0e1c5cf0be2065423441bf881e09e40d0c521146d058606e801707ea3f0412b87a281c7046c51b836b0e6a15741e8800d01c626d42e8811f139e006c30840e38b8a1e341e8800d031e11d407189cf21d202d43a98a390db611bc2f3846314763f741da84b110da21bc3f788bd10c6220c2ed88ad0772058424181530861046e8ca800c818303044f3811b0182279c00f8173034226b406a89ef036a26440eb83472052279408a8823138e03ec4f141b584fe00320d0c0c113ce003400f811d82e60c1c15a40c1801a030400f817307d6003408e89ef0b821ccc3d68021042a40a416f89ad077a279447c91911efa27ac1ac89e305ca12a44598839106a213c460879309060e0c2838990823b003400f81be81ab446c006401f81aa279c00f89e30782003406283eb13ee1eb416b802081bb005c3d540d58236035406e89e281f70fdc16440dd879a00342e787bb0042359c48d89c7003646ea06ac3f9001a0da406e899105a226b406a89e507221d5417289ef19ca0ccc4e340dd8f6227dc00680dd01f6083c47f89e481f703740068843100247bc4e3811f056903762ae8369135a03540eb89e50eaa0464110401f801a007c060c0c513ed007e0608991003e26b400687ad00422cac8c889ef06f20e444f240c181ba003407789f70f5a008410a89591b6a26b43a989e10182279447191ad0f6d03be062800c81bb003439887350c7e27da060c36b0aba0034062895913ee172423a80c1138d03564d6800d06d203544c8855d01c6075c49389c702d21d4c631822081ab003489a89c7039a1ec428789f713de1aa415a40c1a4320d0c05fd191050502e62bb82fc813728a405c89fa811f0e1c14581730bda446c4b789bc80ef29744e2809313ed006e00d80739b6a003200dc4cb001a13642f7801b00e6174410a8223000a01dc4968a391406023c18580ee811f294c00281b5145204540478c9101aa285c24e906514be015c715408f8326050c29e85390f461e9c852891280ef006c04783dd00ee0e3c811821301b901de0478073001a17bc26c84cb09761ffc3fe87c7110601dc500846f013605cc1838438813717ac1c3811702c2432425840778ffa220c047814b00e6006c00684d9099601dc04d80bf02e5026e183844680ef02e43fe88410ffe1f1c047814b001a01cc10a801b0bde12ec06090fb01f61b6c3a981730c4a0c1c07b87b11466045403b809a811f17ac0068073042a006c26c84bb1fe627f451b808f0ffd03760b9902913f503663d88a6e817f06d42948387022e38b40b08989028501ce06c801b001a17bc26c84bb01ba1b6c3d487a30c4a0e5c1d083d7023a02fc0398ff314721ffc2f5808f817211bc3e384b280e702fc00685ef01ba1b6c3d186250f520e5c26c801b01b20e841eb811d00e644ec25d87b114ce271481187fb0ffe1fbc3e382db0c8603ec047817304f61cac14840fb8bd21b4a05fc00d0bde037436d87a30c4a1ea41cb84d9003603641d083d7023a01cc89d826880e7036400d800d09b212ec05f8073135e280c34089e10b8e11bc8e782c50fe6283443485cf226502fe7f990b9017d01ce00d8073137626b44d98363034101ce00d807301f627b481f8a6681f703ec08dc7b113ed01ce00d800d0976173c6b3879d00621a743ad8b7d02e627b44f2811b017201ca08eca53146e28044dc8a2720460ecc3fd8f7f0fde214408e911f0805047651b913b05b629743c6811d011e09ec1438fa70d662854447828f02e503be3d88a6681bb12ec00684d90036037406c826101de02c40e180591ad103be006913b01de09a621c89fc81df003489d84bb09b2006c13080c101dd09865298a3714023cfc100c46b13d503661f582df1efa12ec00684d90036407436d80dd018a080406c826104d211bc06082c505962782134ca1714060f8c13782cb13d9080616584bb001a136400d901d0db6037402c81c314a6))))) (q (q (q (ReplayFast.packedGroup 6 0x93c0ae814b04c209ac10c849f0916029c18285b282bb42dc13b865319de131c005800708f60864806833502ba11941378145047a08bc00e833b012e0964654447b84ee127c0b04479800a127c2034475849e09dc2d984651fa6188c216446d8092035c45c91e288d7084c3ce415f82be275a22ccf2f1eb6107469a440b88b220521d1cd3906ce3d7a0fcc3a3073a102c0fc402d8ce21a44223802c88d33d3c69c83ab1e69119e01282432169119601282771f3d07c60f8840100a9118e25a84010365000e216842f0c46188400584f50005118613c80251ff5000e13b824f0012001c23b80030b6510e62d78438888f0e3414990268873142c7c5441789da1612071ca4301c628421cacf4d1e660e547ae40f38546126c0794411887a3d1a14ac28b00ae3b6414a8f4081c3403440a80e0879f0db451d43b5876a0292153c2a7079d016e02d8940860719c4339838c84370f4410d42bf857e272214dc26108be10fa0ebc26108c210fa01ac27904c20c0c01a807d00f209840eb842e8463105c78640b99dc63da414d8dd8806b02e401a807d00f209841d781d7082208c409482fc882301f4130827906fe40d416c86d50d3e01b21d7c27904c20c0a194c2ab0e990c0e1218250847f029413e8057088d02e613080b909d207840b883de81730c0c11a80b9025208fa181c261060605dc17e4303806a098403e84d50606151409484bd04610c0e01a9029188204ac11fc40f046300d403e8261089209e421d83af04fa3cac7a881f500ae02940d58020806b047403e827904c2005c11f8239048200d4377903506fe1c54388843b01aa084405c883b02e204a418e82310872111a118ce831d3239a472c8e971d361a3c3c88644806b090403e8261018e00d479a8f030eea3caa01ac07d002e1a3406383030ce20984208812902e208c41208239047e00d419483af08c61dd425e8ee488c712f477c43af88760eba194ce9d0eea39e201acef11dbe3c2c7608e171eaa3d6401a8f89065111861c884538486137a223c74d075e41647a1443984fa416470e84fb1ead0be6016845305f1105e78184171e150d7624180a4854f0a9c1ae8438854f3d1c1538f2c8883383c20b8e1885672d1c4eb8b5b16a60acc57d4439879e105c7944433840a005c12443c7878e00820ccc24303323eca218c0a50042130451c442980421ed405641d583aa2d8a211c6571075108627481e08823031c2a2405380a61de46ee43af875e09f21e7cf2b1e8a0e547a841d787be13a40b883ce801b075c006408f811e0032201cb2b0019076e0ed800c823f047c006412b825600321facfd900190c9e193800c83f707ec006426784ce003215bc2b70019088e111800c85fb0bf400643dfa41e00321ecc4b900190f3e220800c807f00fc00641e183c200321e6c4ff00190f068a2800c877b2c4400643b988f600321dbc4ab001901be037800c8433086400642b1856200320a0c141001904c6098800c84230844006432b86560032059c0b300190ece23f800c80bb0174006407180e2003217fc2ff00190916122800c87532474006437186e2003214cc29900190e468a1800c869f0d3c006427384e600320ffc1ff001904ce099800c85270a4c006438f934600320f6c1ed00190e36368800c86ff251400643759ab600321b1c8db00190c1e183800c86c3243400643519fba0032199d0db00190cc6871800c861f1b34006430da2ba0032184c95900190c0e47b800c80b3016400642fba41a0032177d12500190ba690c800c85af18fc006416982d20032168d1bb00190b36230800c8597437c00642c5a2760032161d10f00190ab6617800c83df07bc00642ab89220032151d00b00190a7e851800c853b14ec0064297a12a0032147d09900190a1e84d800c84ff407400642798bda003213bc607001909be2b7800c84d715ec00642698af20032130c5770019095e308800c84a3183c006424f8c120032121c5cd0019088600686250d221e7a10dc3f501b90856488800c8427425c0064093812626d2107d0590b11080627e800c83631d340a1905906a2391a09bc2430019003e166800d079e094400785d1036204dc1fa82ac82fb05f4052409988ce02620f8c1f11dd1015602a8e9283e33bc42108d1e83cb0c7426888e683a71a0c31441cd8e8e0af20e1c24d048e0e1410b821b20f9069671f87031c81066e8088538831f139c2a9896282fb07c4010415f80ae0292083c37b002e041a05cc0b9001904768af800c820f031c0d2868c818f005c7e040c58506026e0cd80a505be40d4062809b07d215847be80c1009a4164316409ba06a0314002819b0136072c16583d2813700346da80cb013627344eb8823099a272a04dc00d1b6a0efc266819b009a41643a6810b1b52031c0af809a818f283c1aa8a18818b00342e580a5001a17bc30880bf8336003480e82cb00b2024c06040a5801a02fc51b80c514ba029450a87ad0a4e00840e18a26817f029450a80bf07e20b2422340bf944e070c15a40a5814a274c00680bf146e031c0e6846c818f02fc51b80a513a6003408389b9018e289c1f8891d088d041e0838a550a1e208c0b99029144d041e05f8a370f622974083802103861aa45134107817e1eec51b40bf817e00140f989b9014a274c0af8a27076e041c17440bf801a02fc5958a54817f) (ReplayFast.packedGroup 6 0x1ddc6e4401f803e0476265872105b603ac08d80b081fb0dcc19c80eb07a9007e265801f01d7146c165401f80b2046c00f405987a20a3a00fc4cb0e4200a416f83d106a2000c00f816906e60d0c857874d041a016200fc2db06b205bc16f82b9003d03860018320803f05cc1e8835100060c8400f4093912224e200fc005041a011400f83b11e0901b610282a10865011651189b5148628ec1df8f928057297c1e883508007113c001802b02e6011403687190e2a127c0498ff91f720e040674093808a127c0528381005601b438a84bf01260b14058843681271c4405a801b1126024a067c2850239024e38880b5003609fc4e7406d805605cc0498045093e033c022806d00e6032c262801b005612fc4d5849f05560abc05287b1017e273a067c403102901b6022849f014a065c1bf8aef012600ac87480b50176100c38681ed102a45340ee806d0986120c1c092068127011424f8099012624e420186c88127011404980cf005605cc3aa816900362732067c3a31eb1024e04c802b008a12fc24f8093115e02c428c88a4812700ac0228173097e127c81a801b139e0e046c881b9058a224a03dc0a500ab024c4f340539eba34dc1af8f4c808b000c21f402b84f209840d5802b089e014c0c9851b016601ec046838f008a404423040538056113c06a8fd704c2403440a9015025210bc03980cf00a6001c81480eb20ee45b419380e1216a3fe412380550f421c6c157801b13ae06e439980fc825309840c3411d8452030207eccfd1b420d9c6d140e1a2da42d47fc831506ae015682d871301c100ae01a802b04c20262015c11d093e03f4227826104f2088c01582fd06fe0844094817102ee25fc8c8801b13ae11340f4823e80570984227811d0e2a054c111871901fa09e41bf839103e2015410885a112fe42140158791206a110c5b140fd84c2108407e802509d2147413c819121f2231419e419184c2113c0afc42107be201c04c408794861a944f34059a0b202941078ea5090235aa014c4cb087d000e08d826b091201640148087206a064421780091fae098425f8939000612840af83b503423d1a0c8c26102e612fc244826b013e09dc12780ff0942029413e844508de16fc7968cdd19b21ddc0c840ff832a1152043d03504c212240a582190052016425f826b037e021c07f817b215e1284052827d076a0de2043c489037e0f4413081730296086401484bf04d6024400d838d016a1ea431289d7229a0e7c1cb8291010e08dc64441bf837a0b44048871508d506863bb8f4c8303109c748402980520164244826b0006046c7eb900d084e37940afc489037e1c4c3324003891209ac001811b0bc500a602c8489096a087c13b87112036122402c84b5043e1c64388849f029606840c08def02be34447338e8d0052204c1178e6082bf122402c826b096a087c388849f016a057a10fc21f1d2106862448059096a1c64244826b1cf23a0c4c381a082bf087c748801b02bd016613084bf091209ac0c1817f232205cc22c8277049e127c2058059003609741c687a90c4a275c1cf8397052209ec3ce914d0636095415980571d1d0a4605284a108de16fc02b8f0319ba33643bd819084f71c5473c87851d29021e052827d20b2015c799405988b21c4c386808704c209ac0c1919102fe12fc00d807304ba0164148833104f61f4c16280cb107611a202cc49f03720162043c26108b209ac24f824f04ee060c8c88179097e12240f680b11e32248c04382f1058a0b6c32585b309ea1c9439685b1003601cc234c2551baa119615787b1139d116622c82d10306464413084bf091209ac08d825d08160ed4250851f1cf21dbc3bd8e9d12fe3a6a22cc261030612fc244826b02360974205811b23223a442228f28885b0e5c19842cd859a1e140e7c77b1eb903fe04f80ff0ef61dbc00b81cf107611a2167c2cf07e902ce05984be884f344c1af8e9487e7053c1d5814d1a050eae7278d0b083a39221c9c4af08f10c1673c8def060a11e216ec2dd17ee04545b8437980ae3ca2182c1511c59055e25a830502ae0564690433f854a1ab219dc1c5038e0fcc6544045808a01241514335881e08ac41f8fce860b381c25a81631a050c0e2a8828314dd0bee13482fa859b3484784835f1e1902be0128193219e2adc2d98045015d0a5e13b85090a26009420f83270f3622341ce8009238616ca11cc3d10895087e74183ab1a2507a611c831c82bb109c14b415382ba054c0f482cd201a090c8c78045043d0b3669a815d02a607a47a483931ea642dc1358e1b1d2e055c10c899f02360f1a10fcb8704ad05760a98d351e920d7c7ad415399de34d40a9849308b2087c166815d00090b3624f843d1eb5087e74b824f04ee33bc0a581571c363fac28a8499091611b42d941bf893e0576127827704c209ac216842f0c461884004800b08ee312a001c49f04c209ac10f800282a7057419f824f1d2e054c13580a7093e1c4438c8ef5080211ac05282231e5e06fc02b8a3b14de26f41bc809a82a7054c053423d93320b344d4415382ba0cfc74b8d35093e00140a98e510606005c11e43038e22161429e838c847b1c4413f826f02e6127c002871904ee08f41069187093a038c1ec8385094508f638880b482bb0f440ae823d201a09660128250847b127c053c303014d05763298cef04ee)) (q (ReplayFast.packedGroup 6 0x40548b680c1001245a40b582d5114100ce00d819706fe00cc001849f000a009c0ca825102620ecc012874d009a41646fc81651c4500ce08f801a804f006c01381af0082000c265801b004e00ac078851b032e127c0198133156e06b48db8273245e0b5419b907b0086070c0488a6118de0e1409e826f03cd00ce02080030996006c013851b032e065402b81011952161491780330a71015e02080030996006c013802b01e2146c0cb8195093e011c91781c703b63e641d083ef11aa0d14032805d00360b6c00184cb00563e9438a88b6808f146c03188ab01e6231a020c0030996006c013802b01e2146c0cb812705e2245404b813307de010402380570b0a040c02ec385027a348202bc51b032a02740cd4047835e006a015c05d0076201c90a82f0804f009c626801a804f132c001849f0056011c0b98055004e006c0cb825900ad01b60cb921500fe0714009814080af00141c38d31000a0e1c40a8449014a117402b8f2a808f006c02a80270056127c265804700b210bc004893880b300941e04047803604ec001849f000a132c377809902be13542249147014a011c26180f708ba08c402b8235045a3af479e80cf08121c3414a40558996127c00d80910169009e00d80bb0036009c01fc70d0169009e127801b032e132c0ca803f0b6601540018045004e1c7402c922f0692030c15485390872081a02cc4cb005600fc02a8003049e006c0cb81950b66127c00288cd02a60164284826f0a1612d40d98173064e0294200808701c62b241044059832e03fa02ac4cb049e006c0cb81950b66127c0488715000601140cb8683002e0154212869b04b6424a022c4ef008901560cb8195000648bc17c8539008b13ac2c2403f803602ec019c08b127100ae00d8197093e132c207805107d210341cd802b0052022c34b88a1238600be8d5822f0e3900ae05283e91efa15840588071081e065c0ca8003000a094409885a1004a0ecc026802b007e0904358905908823d5a015cd0519f20a2c21a808e8053006c1f482e9032e0654001824f0a7235141c4402789e2105a00fc3a7073a32b418f9058803701cc00f801b004e07cc4e7402780360fe4449801f0006127c00282c505020c2c183911102e6050c6098e3c803f006c013849f014a000c00289c91356007c4e783db00520b14060911111a500a600f84650051007e24f801f0149009e24f80a50006009a014c0cb093e000c0528db3004f083400d801f817e26aa006c1bd085a1e72000c4cb0006007c006802706ea00ac1c280290d3a0f44312870f00020f6435d832b02d201cc3ea80fc8053000c013800d099600a41ba802b070a1a2c00f83d107b201cc06586250e1e05a41a0865b048e00bc35e80050686195c35d832b02e60d4482c80c101c600cc02c8dc28067444413281171ab100ae00f802b0e1e0e341e8862505b6132c65c804480571a2c0148027001a007c265800300660c44362832b005600140a1808902e500ce03983d1099600cc0b783710a8100ce34584cb03a61c7c0148027001a007c1e8835100e605cc0198c970fbe02540ff84a7030d00ce01480730d16009c006801f07a2000c1ec81690c4e1d6410e86bb0cae001410180cb02520abc3d880e28053007c08f8027001a00a435d86bf14d100a61e890e9215e000c05a86df07b2223c0494027803e0f441a884cb0006009c05a90e907ee157c385842300520f6432c865b013e00cc18e8343215900ce1fb811f000600ec81790ac805300cc00f802721d202d436f802902de132c022c8a500a900ce1e88027005205bc1fb81950792112c1298938804f046c014816f02e601cc065868b001a0f441a884cb0006001401382c505b607f419581d30286325c1ac80330a36016c0228c131b5601663d882ae8067132c1654027800600a40b7817300e61a2c2a5800d003e0f441a884cb00da01642a386f1004e0e340b483310e1e325c1eb916906b2037c075800500b6418c1e94027803e01b402c86f107a20d442a38b0300060014014816f02e601cc00687530ec20dcc17383190796016c05283d3004e00ca044c00301ee304c721406d8d1600a40b7801f0996196c17f806d059e074c119809e80db0f441ec8b030de241fc3b0838c80ab046c16886d6806728ec05280c106a629bc81f89bc801b0f441a8801f061203bc21181f307d609fc16f84cb000610fc1ba811b243a46447be826702e641fc08588a50686003482c804d02b60f4a00fc68b003d00ae2658374803f046c02a84cb023a007c05283ad0ed6132c39080a500060014019802902de05cc16f83d106a201cc01589cf14760a24013402b803e0154265811d0e420294051841b00060014019802902de05cc2a582b90e361b6c1e8835100e601b44eb8a05005610640e8838a80db063c036811703a20f74641406d93561ec48c389de80ab00cc08e84cb0e4200a40b7817305be0f441a88073000603dc1ec816902ba1d4c00280a504060fd41e7802706da273a013c4e7022e17a460c8889100647bc52189fd004e28e2019d0af09961c8416d90e900e641d4265871b005205bc08f811d003e1c8416f86df07a20d4400180bb1f3232a4133811b05a20384044810907aa0f6403681eb00660294051815901f206441b680548323353423e8d52806700cc0524187800604f40d841299b8e) (ReplayFast.packedGroup 6 0x12bc0fc803b00fe002400580791c0e053403a8e4280f305640aa8ddf00eb03240a0403b84ee007c7fa803b0a2e14449049011055a0b1a01ec01f0b0a019c00e803d096a01bc02ac02900360152038c3b709bd01be127801f0036245c02d80b501763c9c6d3403d80ce09dc00f8585003a08ec01e806f00da00240058007007601c44b9814107de20143d440719cf2071c18283ef206204f2037c067047600f473c822b02e6007c2c2801b006e01bc7168071000a080423c82e120621cec09e4071803e006c08b815100d637bc81882c71fe901be73c8277003e064c24e8917027a0c1441f86250a22404c161403d803e161400d803d00b6245c09a403d803e01b40048007016a201405d401d89aa06cc00f85851cd20074207806f189e435401e90cf00b642bc874834b12e501be03384d5003a103c0b98e69003e16140d9801b000e017c0368e3d00b6245c1c9811700d5007603384d51cd209dc00f858503660074257806f00e2001c036805b122e11e2038cc4f21aa01fc867833b00b501be4b98741006d00760d9806f003a017c71e401d80de13540d98e3d003e01fc4b98741003901be26a8e69029a007c2c28ef31c06145c3bb8ef680d7039c0ea4069822e046407782dd0f5a2d5a033c2a700bb007c09b405787f21eb411e89a90d8e0c4a02ac7ad0159013e3778d7b0e0a1bdc6cc80cd1b39012e00081368093069438487051ca5010e32b82bc808305dc00a403f82e2005200fc043003e06f40258489007e095c0cb8049030100fe021801f00aa1224025826b04c200fc02b84b5009e010202bc277037a236420f848b08720c9a027c26104d6015400f803f15de43a40ca81bd05ee229465c804f064e0af405a403f84ee010c00f81bd0912012c1358451096a03fc020401f800600fc24484df00d6015400f834b02d1007e001826b00d200fc02e804b00aa05ec244866100ae09340358067091609dc127817504c20cfc0208149003e036c2d9406b84d61224034866100ae01540bd804b049101a602b803f04ee093c02a817b0096122400184b50082065457780bb07ee02d487e87f7054a092a02bc03f04ee12240018160807f00fc2448003014e01540bd804b091209ac04f81fb0e9a0b3202ac05500871224021405580ae0154025848904d600cc00184b511b2054c1b1805d00cb3a6c3c880ac80bb19743a4883b088d015e857804080ab12240258181091242bc024404b82f20052024c0330876000c02a4041806610ec135827d000600843dd87ad0512290a00ac04b002a00d60cb922e802b01f402b804b006a0104121805d00920054187803500961ba433b827702fe09ac6528243000601e403a8069114a01943b040699b4a0c04490819880930124020405d8526012a020c04100af000c21f826b091200fc20580a7087e122411180330006147c02ac411078e1282025c03500fa012c02a826b00ae090c127840b215e000c0be8223006610f422280a71e71015e8578055006a012c03e8015806605cc111826b04fa139c001843d0306152c03583d104ae12ec00a886110fe029c78683ff0ede14b42f485e716b901561e0843f00fa000c229404b80aa000c03e810700960dec0c4844903be22c202ac04b02e601f400183d104a20094121881504c612dc224404ba15e060c0258e9d0ede39e2025c07d0096010c13b824f000600cc0c1817f04d601d403c822300aa229461f8cb91cf2015c170823300ba295c33280650e9e1dec74d40658c5613cc36c802308e6137a02ec31704e20f241cf83a70471015e1358033000639a41fe8b25129e44fa02ac04b04ee060c0bf826b0a9600cc0b9822300060fc431280551cf239a41fe8b25136a0f143bd81a680ab060c03a807900fa00cc00182e10456202c1a682ed0272137a025c07d0006012c053851e809709ac205803f84860b2a019c0ef0706012c01f848904d600cc00183d104fe0c241f591af01ba2ca43a69059073a0f0c02a824f00ae11c41a790270b664174490833501ae061202bc6d50d3e14aa02ac257048605f436a869f1ecd013e13b848d0b65012e14683830731010600184de807f00fc01981730706000c13f830901de0f048d78b29069e2294012824307860adc7e38040807f467c019817300060f048d78457004a090c3a690590daa0b8c01f404984860f02021c003014d01061719059007f0c0c7b740338006075c201838304c200cc001829b0316048c097812d031a0ac40da803f0daa02340278fbd05b2043c6498ae8807f098401980030536062c091818d056206d401f808d0786013c45f8068807f00fc2d08390807f06d40198261042a25fc1308003056206d48d782e320b23c943c38f6e806700d41c183af0006098401f84030066063403780992152482201fc0d504c2062c0c680d3036a09e43a6803f055a02cc04680f5202206a417b81ba807f034c0878049013100ce26f8146805f006c168402980360082013c4df0037006c626801b07ee006c01f8055099600cc00d8197038e025c014824f093e000c0028027014a01ac0ca81530e3a1a5c23a85b30a7210e40b9858508c60c9c2868087027e038a014c0330036127c16f840f00a20fa4014840d0d2e23a4045839b0d2600bc1dc40338996127c00d8027006601540cb806b04a2026401281971ff2119c025842f1fae))) (q (q (ReplayFast.packedGroup 6 0x2e0058bca801f002481480f6801b00248148003002a03da005c3e71761002600c8009001600cc25780ef06ca0dac00687ad217a2f2a006d0bd143d002e00480f7001200643c3877b0ede1e1400f800b056e3d5a005c01f07a204d400587a3001a3db4327802c8017007c0de830d197222940058f6b0e460af43b0867b003e032c05c80210f7627f2005c1bd0ce600c43768212801300643c3877b0f0a0074004800b026a088c00f83d10c4a05a43ae81ef094a0b845928efb1dfe031c850800f06c23bac77e80b106ba35f2005c009002200a400e83f102d200643c2802303de0ea4155805b05c22c941688e6f08b6031a004c011005200741e8862502d21d641f880190ef61e141ac86390012008c00b81bd07520aac005801700b60a1c756865f161500261e8862502d21d6431c87870ef61e141ac8017003e3dac32e865f00122c2a008c01d07a218940b4875907e20c8c00c87870ef61e1416482e70022052c00f802b006a00dc31c80171ed644c404c800980fa002201bc03704be0bd41ac836f108e3fdc0fe85b112fe44c405e403785c22c9477d897f1dfd00d61f882c9085100ae20180118052006400e83f1059201ac17383d10c4a05a43ac87870ef61dbc1ac850506da0044015803b0eb21d7401a83f10592307460a81e316420c945dd85c9006e0e7401c403b8eb21ba431c8217039a08140f28432807300941e883e321ca08943fd84e50fde476c0d1862e806f0fc41648c1d0eb21d7401a8b210b9230542f486db05d61ba434886991776302c32083e319de47fc19680df078a2e2a01ac2e703260f2c08187e308262a041e2861b0efd00460358a430f5a14d460a81e309ce17042f485310022220459088770796213406f8ac28053007400c8aef005203ec282836d004200ae3d68a4280532bbc00e802906d60da44cc4029803a006450f87bb1421008e00c850506da0dac1d287ad17ad007600c8033095e03bc1b58c2b143e1eb451040198006006c025401586b24642008c19f0b4d002e003801f0b0a144c02e800b052e004402d80648023007c2c2817304ee002c14b805b080e01ac08b801102a6125c32c90f70d9e088465c838c8023034401b8e32801709dc28a850903261254057400780ce002400f858500260054003805b122e0152003c019002a0044009817300ce002400f8585000e006c25a8037001638b408b806b00361cec26f4019802a0044009817300ce002400f80070036136c5928019096a00dc716811703de01aa00cc009000e004c033801b164a007c00a81d900b5005600880670012001c1f78015012e006c038401584ee0fbc0e382b9042e092c1a181688023004c0338009003e001c00d80150402004200ac01302e6002400f80150032016c0a18c131c59006685780670012093c00f858504da43a405a8d61028a32e445282bd039100560098067001209dc00f8585032612741c28015005642bc05d815718de011a00ac0130012007c09e83851cf2001c200817312fa050c721401380ce002413b801f0b0a006c009819305de0ab4288848f09bd004e0048067000e0ae4207837d06ee007c127858500260ba4028895b112231bc03180231f320adc0e440138012019c00382b9081e0df41bb801f095e05cc12785850036050c184829d00ea011429282c721aa00a2004c00902e5003e348804280130024224400b80360044002810508f100261c08009001e001c033801b1c2e002c00984af002200141de80a88027001c04c804104620fec01984bf15de0054090805f0572273c4da819d098600e40118083010a13140db81c0801700240078099000e019c00d800b006612fc020801504620fec0098a3d1326006406d81e104fa26d400e819d01da02ac261401d936a03a45084013800e0264033801b0012002c020823107f6005425f8033136a067426180390256049401d8b24801712bc008810d09b600d40544009801e026400382b9029600241c382311c2e0534726805f00fe002c91483871c2e02640a5814d1c9a017c62782a3001208c411a8373009a033c29181e10556195c2cc400f8132001c15c8067003600fc86a8807002601840078173070e00740158e4d022e0084609900f139e0afc16083ed138d007604c803f21aa0164665400f807e006c257801109b600147d4800f19d1001e00e8007013208ec11880070f0a13247a8403b8142137a004c16702b2385a003c01d00ce007c2c2803d05b2001c25a823b046600247fa85170076004c904819319d100260038067096a08ec73c801f095e0b4c13b8def02a201b4716400780ce007c16982d904ee093c00d8007047610141be8377001201a41c4898109bd01a600f814300d101d6391829c80d3007c1f984ae8013007c257806704ee093c2c2801b02e60024288838903260aec014c0690755002600f85850a2e0b5c033801b00f2054c00482ad091e0b8a004c067003e161428b82d700f2054c25780290df605cc00d869f12b626040348e4e800f007c2578585000e055c28b80090f0a01d203cc01b091a1b5203acf03083a3482004c1cf1e19001e033801f095e07e416c82d304ee1614119803b000e0024036c9731b7a00dc1f78ca2801307dc1ad8e06800f019c00f82d9095e08cc169801b0012001c02f806d066a1e140fa82dd1c85002600f80670b0a) (ReplayFast.packedGroup 5 0x1c4e78011001a0832008c001003a0a2451d90311422001c05280210bbe33ec4f381ef1445002e03782d0800f000415a800b20520f4400081730016001c01083f106c200041e881f501ba0e047a840078002002c00883f1004228e4018800107a209a40fa80dd078e001c67684951e8d0026004841480230f44000830920520f9412183c10596089c06e8fcf000e0e7400840138066013401990590e9a042c712400b8016007a007c0010505002e1e88243005e0f44121825107a20004053802103ea006418480330026002c0b9800f069e22940a18023182610ac1698c99098e0052005c00107a2152c010801906121d4c0f980ef00661d5c137800a802700041e8854b014e008400c83090ea607cc077803300261d5c00d800b80ae1eb400589df146629bc4e283e1022a072c0154019861200cc121819505d20ef4165853d079a089c00880190025007e000801f136a0eec09a401f806a05cc01b89cf14460f8400f8143133204640e58c490ffa1fac07b895d0aba037c0a7816c806f00041e88195003e00d4121813521d202d41448cb90cee229451d87611f3a044436c87290102123417d8136806b00d4000826f006100d600082ab0269007e1e88243003d00c651d8289026900be1138256805b277c0e589a8803b000415a401b84de057a00cc0730435000e0de8f268003000400c800300361ec4511401b87a20004001802f0036095c28d801c803300bc0008a33000740a400c400187a200bc00d8003064600b48c8837d06b2095c12285a50a36009412183b30d62001482c804d1bf200040e5809b13be29bc510856105ca01dc39b400187a200b48c8802f0036095c01286b10006169428d837d048a0ecc02690591c42090c00082f2805b00b401780030f9a0064016802f00360a7c165851b087e2c9c782832f022a0d1c06c402d8036006414f8a3b005e290c00189990596146c21f89b5164e0efc1aa8f048057039486b402981aa05ca00fc01f04a1008e00f8584802b00cc0a1800f004205cc60980488023122c1278277003e125413a85b2801f00cc257400b80120354005400d803e0aaa005c00b003e0aac0058033001a04d2005c00d001240a43b787850016008400287ad0562029c007813d080e1dcc1fa810504161a9c1708f00801f03bc4d4400b801a002481487870ef61e141b2836b001e0c24077827f00160a34008896d1076005421f401d8486005a00ac16f014e0e54824805280230c241f5827f01de40a413c80110029005e4d980c51465005605384df12da090c41d8f6b19ee1fda008c16f12da20ec7b5845f1a82058c755400b80161eb450f83e7175d)) (q (ReplayFast.packedGroup 3 0x141748113001621bc441800d0ebe0d0c615817300120a64281400d801621bc441886d1066000c0f980ef000e00cc00290bd001a035482c800f002e288447189c4801b0f4417481132036001c028869706121d4c07783eb006605cc1c485e7004a46040078a6e801700041e880032036001c0288697016e0ba40ca86db03e60c240778033000a02940108cb30bce05cc06a853d087e009c85e83290766013482c8e231bf20594684845f0f06004a001c001026a00741448a3b005200741448a3b0666000400e8289147628e40038431014a00844da800d0006279c03d80b10556177c134800b004e013a006c01d136a) (q (ReplayFast.packedGroup 1 0xc00490bd0002000c0f980ef0066008482c804d0e9a042c6fc87ad005a2712004c3d1004a0a6401382ca800b0f4400183090ea607cc07780070066) (ReplayFast.packedGroup 0 0x8003004203bc2a18005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30283 : (runProg 6 (evenMask 217) (s30283,get4 s30283 0) p30283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h99 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z922 84),(R (R Z4817 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1626 64),Z5719,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2454 64),Z7228,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z4907,Z1142,Z1142⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨(R Z2651 u20 20),(R Z7441 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨Z2157,Z6753,Z2157,Z2157⟩,⟨Z2856,Z7676,Z2856,Z2856⟩⟩,⟨⟨Z607,Z4694,Z607,Z607⟩,⟨(R u84 Z1453 84),Z5439,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2289 u124 124),Z6982,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4836 u8 8) u72 72),Z980,Z980⟩,⟨Z1736,(R Z5766 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨Z1177,Z4952,Z1177,Z1177⟩,⟨Z1970,(R Z6307 u80 80),Z1970,Z1970⟩,⟨Z2749,(R Z7462 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,⟨Z1359,Z5144,Z1359,Z1359⟩,⟨Z2185,(R (R Z6830 u35 35) u99 99),Z2185,Z2185⟩,⟨(R Z2892 u128 128),Z7720,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z693,(R (R Z4744 u8 8) u72 72),Z693,Z693⟩,⟨(R u93 Z1490 93),Z5512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z7019,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,Z5958,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z7337,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨Z1216,Z4991,Z1216,Z1216⟩,⟨Z2033,(R (R Z6414 u35 35) u99 99),Z2033,Z2033⟩,⟨Z2774,(R (R Z7532 u35 35) u99 99),Z2774,Z2774⟩⟩,⟨⟨Z560,Z4334,Z560,Z560⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨(R Z2236 u99 99),Z6866,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2989,Z7750,Z2989,Z2989⟩⟩,⟨⟨Z750,(R (R Z4763 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1527 93),Z5552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z7107,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1096,Z1096⟩,⟨Z1864,Z6086,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7413 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,(R (R Z4006 u8 8) u72 72),Z460,Z460⟩,⟨(R Z1251 u72 72),Z5017,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6546,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2817,(R (R Z7600 u35 35) u99 99),Z2817,Z2817⟩⟩,⟨⟨Z581,Z4532,Z581,Z581⟩,⟨Z1419,Z5264,Z1419,Z1419⟩,⟨Z2255,(R (R (R Z6937 u35 35) u80 80) u99 99),Z2255,Z2255⟩,⟨(R Z3049 u124 124),(R (R Z7787 u35 35) u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4799 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1565 29),Z5618,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z7182,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4821 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1654 u128 128),(R Z5726 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2472,Z7241,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z4911,Z1146,Z1146⟩,⟨Z1948,Z6202,Z1948,Z1948⟩,⟨(R u84 Z2670 84),(R Z7447 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,⟨Z1333,Z5106,Z1333,Z1333⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨(R u64 Z2860 64),(R (R Z7697 u35 35) u99 99),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4714,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2294 u124 124),Z6986,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1751,Z5777,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z7296 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨Z1193,Z4959,Z1193,Z1193⟩,⟨Z1974,(R Z6334 u80 80),Z1974,Z1974⟩,⟨Z2757,(R Z7470 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z545,Z4194,Z545,Z545⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7733 u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,(R (R Z4749 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1496 93),Z5521,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z7050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),(R (R Z4861 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z5990,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R (R Z7353 u35 35) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3974 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4997,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2041,Z6451,Z2041,Z2041⟩,⟨Z2778,(R (R Z7536 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨Z564,Z4356,Z564,Z564⟩,⟨Z1404,(R Z5239 u103 103),Z1404,Z1404⟩,⟨(R Z2241 u99 99),Z6901,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2993 u124 124),(R (R Z7771 u35 35) u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4770 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z5587,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z7125,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3337⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3675,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1111,(R (R Z4883 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1869 u99 99),(R Z6111 u80 80),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 Z2579 49),(R (R (R Z7425 u35 35) u80 80) u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,(R (R Z4016 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1286 93),(R Z5032 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R Z6570 u35 35) u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2828 127),(R (R Z7643 u35 35) u99 99),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z585,Z4540,Z585,Z585⟩,⟨(R u60 Z1426 60),Z5281,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2259 60),(R Z6942 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3056 60),Z7819,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4803 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5648,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R Z7190 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R (R Z4827 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5734,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7249,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z256,Z3741,Z256,Z256⟩,⟨Z1151,Z4922,Z1151,Z1151⟩,⟨Z1956,(R Z6235 u80 80),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R (R Z7453 u35 35) u80 80) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z511,Z4104,Z511,Z511⟩,⟨Z1343,Z5117,Z1343,Z1343⟩,⟨Z2175,(R Z6783 u80 80),Z2175,Z2175⟩,⟨Z2872,(R (R Z7701 u35 35) u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4736 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5476,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),(R (R Z7002 u35 35) u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),(R (R Z4845 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1761,Z5798,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R Z7300 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3854,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1197,Z4969,Z1197,Z1197⟩,⟨(R Z1998 u35 35),Z6354,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2763,(R (R Z7492 u35 35) u99 99),Z2763,Z2763⟩⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨Z1384,(R Z5168 u103 103),Z1384,Z1384⟩,⟨Z2212,(R (R Z6849 u35 35) u99 99),Z2212,Z2212⟩,⟨Z2946,(R (R Z7737 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4755 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z5530,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z7070 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1855,(R Z6042 u80 80),Z1855,Z1855⟩,⟨(R u113 Z2550 113),(R (R Z7365 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3982 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1231,(R Z5004 u103 103),Z1231,Z1231⟩,⟨(R Z2053 u8 8),Z6494,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2782,(R (R Z7569 u35 35) u99 99),Z2782,Z2782⟩⟩,⟨⟨Z568,Z4436,Z568,Z568⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u60 Z2245 60),Z6910,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2998 u124 124),(R (R Z7776 u35 35) u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z783,(R (R Z4774 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1535 93),Z5601,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),(R (R Z7138 u35 35) u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3684,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1122,(R (R Z4889 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u109 Z1905 109),Z6127,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z7429 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z491,(R (R Z4030 u8 8) u72 72),Z491,Z491⟩,⟨(R u93 Z1299 93),Z5047,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6586 u35 35) u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,(R (R Z7653 u35 35) u99 99),Z2844,Z2844⟩⟩,⟨⟨Z593,Z4584,Z593,Z593⟩,⟨Z1440,Z5299,Z1440,Z1440⟩,⟨Z2270,Z6952,Z2270,Z2270⟩,⟨(R u60 Z3060 60),Z7830,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4807 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5659,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2412 109),(R Z7194 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z4831 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z7259 u35 35) u99 99),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3760,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1160,(R Z4929 u103 103),Z1160,Z1160⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R (R (R Z7457 u35 35) u80 80) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2181,(R (R Z6797 u35 35) u99 99),Z2181,Z2181⟩,⟨Z2885,Z7712,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4740 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2307 45),Z7010,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1829,(R Z5833 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2519 113),(R (R Z7323 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨Z1201,Z4980,Z1201,Z1201⟩,⟨(R Z2002 u35 35),Z6378,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2770,(R (R Z7513 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z556,Z4248,Z556,Z556⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨Z2219,(R (R Z6854 u35 35) u99 99),Z2219,Z2219⟩,⟨Z2965,Z7742,Z2965,Z2965⟩⟩,⟨⟨Z745,(R (R Z4759 u8 8) u72 72),Z745,Z745⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z7083,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6062,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R (R (R Z7402 u35 35) u80 80) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3992 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1238 84),Z5008,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2070,(R (R Z6533 u35 35) u99 99),Z2070,Z2070⟩,⟨Z2786,Z7590,Z2786,Z2786⟩⟩,⟨⟨Z577,Z4492,Z577,Z577⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R u60 Z2250 60),Z6929,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3038 127),(R (R Z7780 u35 35) u99 99),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z790,(R (R Z4778 u8 8) u72 72),Z790,Z790⟩,⟨(R u29 Z1554 29),Z5608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z7152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3710,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1137,(R (R Z4896 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R (R Z7435 u35 35) u80 80) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,(R (R Z4042 u8 8) u72 72),Z498,Z498⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨Z2150,Z6714,Z2150,Z2150⟩,⟨Z2850,(R (R Z7658 u35 35) u99 99),Z2850,Z2850⟩⟩,⟨⟨Z600,Z4656,Z600,Z600⟩,⟨Z1445,Z5431,Z1445,Z1445⟩,⟨Z2279,(R (R Z6973 u35 35) u99 99),Z2279,Z2279⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R Z906 u20 20),(R (R Z4813 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z5708,Z1606,Z1606⟩,⟨Z2435,(R Z7199 u80 80),Z2435,Z2435⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z923 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1627,Z5721,Z1627,Z1627⟩,⟨(R u64 Z2455 64),(R (R Z7229 u35 35) u99 99),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z4908,Z1143,Z1143⟩,⟨Z1943,Z6190,Z1943,Z1943⟩,⟨(R u84 Z2661 84),(R (R (R Z7444 u35 35) u80 80) u99 99),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,⟨Z1327,Z5093,Z1327,Z1327⟩,⟨Z2158,(R (R Z6755 u35 35) u99 99),Z2158,Z2158⟩,⟨(R u64 Z2857 64),(R (R Z7688 u35 35) u99 99),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z611,Z4696,Z611,Z611⟩,⟨(R u84 Z1456 84),Z5441,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2291 u124 124),(R (R Z6983 u35 35) u99 99),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R Z4838 u8 8) u72 72),Z988,Z988⟩,⟨Z1737,Z5770,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z7275,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1178,Z4953,Z1178,Z1178⟩,⟨Z1971,(R Z6310 u80 80),Z1971,Z1971⟩,⟨Z2750,(R Z7463 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2186,Z6832,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z7721,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z694,(R (R Z4745 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1491 93),(R Z5513 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z7024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1036 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,Z5962,Z1834,Z1834⟩,⟨(R u49 Z2526 49),(R (R Z7344 u35 35) u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R (R Z1222 u8 8) u20 20),Z4992,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2035,Z6418,Z2035,Z2035⟩,⟨Z2775,(R (R Z7533 u35 35) u99 99),Z2775,Z2775⟩⟩,⟨⟨Z561,Z4336,Z561,Z561⟩,⟨Z1396,Z5233,Z1396,Z1396⟩,⟨(R Z2237 u99 99),(R Z6886 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2990,Z7751,Z2990,Z2990⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4764 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5555,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z7115,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1101,Z1101⟩,⟨(R Z1866 u99 99),Z6102,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2574,(R Z7415 u80 80),Z2574,Z2574⟩⟩,⟨⟨Z471,(R (R Z4008 u8 8) u72 72),Z471,Z471⟩,⟨Z1254,Z5019,Z1254,Z1254⟩,⟨(R (R Z2081 u72 72) u103 103),Z6554,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u127 Z2818 127),Z7612,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z582,Z4534,Z582,Z582⟩,⟨(R u60 Z1420 60),Z5266,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2256 60),(R Z6938 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7788 u35 35) u99 99),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4800 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1567 29),Z5621,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z7183,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R (R Z4822 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5728 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),Z7243,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z4912,Z1147,Z1147⟩,⟨Z1951,Z6210,Z1951,Z1951⟩,⟨(R u84 Z2673 84),(R Z7448 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨Z1335,Z5111,Z1335,Z1335⟩,⟨Z2165,(R (R Z6770 u35 35) u99 99),Z2165,Z2165⟩,⟨Z2867,(R (R Z7698 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨(R Z616 u80 80),Z4716,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z5460,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6987,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1021 84),(R (R Z4842 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z7297 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1194,Z4962,Z1194,Z1194⟩,⟨Z1975,(R Z6337 u80 80),Z1975,Z1975⟩,⟨Z2758,(R Z7471 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z546,Z4196,Z546,Z546⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨Z2199,Z6841,Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R Z7734 u35 35) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4751 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5523,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2321 109),(R Z7053 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1040 84),(R (R Z4862 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,(R (R Z5994 u35 35) u99 99),Z1838,Z1838⟩,⟨(R u49 Z2531 49),(R (R Z7362 u35 35) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3976 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5000,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2042,Z6454,Z2042,Z2042⟩,⟨Z2779,Z7546,Z2779,Z2779⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1406,Z5240,Z1406,Z1406⟩,⟨Z2242,(R Z6902 u80 80),Z2242,Z2242⟩,⟨(R Z2994 u124 124),(R (R Z7772 u35 35) u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z778,(R (R Z4771 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1532 93),Z5596,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),(R (R Z7128 u35 35) u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1114,(R (R Z4884 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1870,Z6114,Z1870,Z1870⟩,⟨(R u49 Z2586 49),(R Z7426 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z486,(R (R (R Z4018 u8 8) u72 72) u103 103),Z486,Z486⟩,⟨(R u93 Z1287 93),Z5036,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6574 u35 35) u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2831 127),Z7645,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z588,Z4546,Z588,Z588⟩,⟨(R u60 Z1429 60),(R Z5288 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2261 60),(R Z6943 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7820,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4804 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5654,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2397 45),(R Z7191 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R (R Z4828 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7250,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1154,Z4926,Z1154,Z1154⟩,⟨Z1960,Z6242,Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R (R Z7454 u35 35) u80 80) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,⟨Z1345,Z5127,Z1345,Z1345⟩,⟨Z2176,(R (R (R Z6784 u35 35) u80 80) u99 99),Z2176,Z2176⟩,⟨Z2876,(R (R Z7702 u35 35) u99 99),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4737 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5479,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),(R (R Z7003 u35 35) u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1762,Z5803,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z7302 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨Z1198,Z4972,Z1198,Z1198⟩,⟨(R Z1999 u35 35),Z6362,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2764,(R (R Z7503 u35 35) u99 99),Z2764,Z2764⟩⟩,⟨⟨Z551,(R Z4224 u103 103),Z551,Z551⟩,⟨Z1385,(R Z5170 u103 103),Z1385,Z1385⟩,⟨(R Z2213 u35 35),(R (R Z6850 u35 35) u99 99),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u60 Z2958 60),(R (R Z7738 u35 35) u99 99),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z722,(R (R Z4756 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1503 29),Z5533,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7073 u35 35) u80 80) u99 99),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7371,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3984 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),Z5005,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2056 u8 8),(R (R Z6498 u35 35) u99 99),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2783,Z7575,Z2783,Z2783⟩⟩,⟨⟨Z570,Z4442,Z570,Z570⟩,⟨Z1410,Z5249,Z1410,Z1410⟩,⟨Z2246,Z6912,Z2246,Z2246⟩,⟨Z2999,(R (R Z7777 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨Z784,(R (R Z4775 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1536 93),Z5602,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),(R (R Z7139 u35 35) u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3691,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1125,(R (R Z4890 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z6130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R Z7430 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z492,(R (R Z4032 u8 8) u72 72),Z492,Z492⟩,⟨Z1304,Z5052,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R Z6590 u35 35) u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2845 64),(R (R Z7654 u35 35) u99 99),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z594,Z4608,Z594,Z594⟩,⟨(R u84 Z1441 84),Z5308,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2272,Z6956,Z2272,Z2272⟩,⟨(R u60 Z3061 60),Z7834,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z883,(R (R Z4808 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5676,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7195 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z970 84),(R (R Z4832 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u49 Z2494 49),(R (R Z7260 u35 35) u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3762,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1167,Z4930,Z1167,Z1167⟩,⟨Z1966,(R Z6294 u80 80),Z1966,Z1966⟩,⟨(R Z2731 u125 125),(R (R (R Z7458 u35 35) u80 80) u99 99),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,⟨Z1356,(R Z5140 u103 103),Z1356,Z1356⟩,⟨Z2182,(R (R Z6809 u35 35) u99 99),Z2182,Z2182⟩,⟨(R Z2887 u128 128),Z7715,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4741 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1486 93),Z5504,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),Z7011,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1830,Z5858,Z1830,Z1830⟩,⟨(R u113 Z2521 113),Z7333,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,Z4981,Z1203,Z1203⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨Z2771,(R (R Z7522 u35 35) u99 99),Z2771,Z2771⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,⟨Z2222,Z6856,Z2222,Z2222⟩,⟨Z2978,Z7744,Z2978,Z2978⟩⟩,⟨⟨Z746,(R (R (R Z4760 u8 8) u72 72) u103 103),Z746,Z746⟩,⟨(R u29 Z1508 29),Z5538,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z7084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1861,(R (R Z6066 u35 35) u99 99),Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R Z7405 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3994 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1240 84),Z5010,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2073,(R (R Z6534 u35 35) u99 99),Z2073,Z2073⟩,⟨Z2787,Z7591,Z2787,Z2787⟩⟩,⟨⟨Z578,Z4508,Z578,Z578⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨Z2251,(R Z6932 u80 80),Z2251,Z2251⟩,⟨(R u127 Z3042 127),(R (R Z7782 u35 35) u99 99),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z793,(R (R Z4779 u8 8) u72 72),Z793,Z793⟩,⟨(R u29 Z1555 29),(R Z5609 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z7155,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3713,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1138,(R (R Z4899 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z7437 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,(R (R Z4044 u8 8) u72 72),Z499,Z499⟩,⟨Z1317,Z5064,Z1317,Z1317⟩,⟨Z2151,(R (R Z6722 u35 35) u99 99),Z2151,Z2151⟩,⟨(R u64 Z2851 64),Z7667,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z601,Z4666,Z601,Z601⟩,⟨(R u84 Z1447 84),Z5432,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2281,Z6974,Z2281,Z2281⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R Z907 u20 20),(R (R Z4814 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1623,(R Z5709 u103 103),Z1623,Z1623⟩,⟨(R u64 Z2445 64),(R (R Z7206 u35 35) u99 99),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z924 84),(R (R Z4819 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1637,Z5723,Z1637,Z1637⟩,⟨Z2457,Z7235,Z2457,Z2457⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z4909,Z1144,Z1144⟩,⟨Z1945,Z6194,Z1945,Z1945⟩,⟨Z2666,(R Z7445 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,⟨Z1328,Z5103,Z1328,Z1328⟩,⟨Z2159,Z6757,Z2159,Z2159⟩,⟨(R u64 Z2858 64),Z7689,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4702,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),Z5443,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),Z6984,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨Z35,Z3542,Z35,Z35⟩,⟨(R u84 Z1017 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z7280,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨Z1184,Z4955,Z1184,Z1184⟩,⟨Z1972,(R (R (R Z6314 u35 35) u80 80) u99 99),Z1972,Z1972⟩,⟨Z2754,(R Z7465 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,⟨Z1362,Z5148,Z1362,Z1362⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z7724,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z695,(R (R Z4746 u8 8) u72 72),Z695,Z695⟩,⟨(R u93 Z1493 93),Z5517,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z7028,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1037 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1835,(R Z5970 u80 80),Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z7347,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3879,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1223 u20 20),(R Z4994 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2036,Z6426,Z2036,Z2036⟩,⟨Z2776,(R (R Z7534 u35 35) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z562,(R Z4338 u103 103),Z562,Z562⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R Z2239 u99 99),Z6887,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2991,(R (R Z7769 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4766 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5557,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),(R (R Z7119 u35 35) u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨(R Z1867 u99 99),Z6106,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2575,(R Z7419 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z472,(R (R Z4012 u8 8) u72 72),Z472,Z472⟩,⟨(R u29 Z1255 29),(R Z5021 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6558,Z2083,Z2083⟩,⟨Z2820,(R (R Z7634 u35 35) u99 99),Z2820,Z2820⟩⟩,⟨⟨Z583,Z4536,Z583,Z583⟩,⟨(R u60 Z1423 60),Z5273,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2257,(R Z6940 u80 80),Z2257,Z2257⟩,⟨(R u60 Z3054 60),Z7797,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4801 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1580 93),(R Z5628 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z7185,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z4824 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5730 u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),Z7245,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨Z1148,Z4917,Z1148,Z1148⟩,⟨Z1953,Z6218,Z1953,Z1953⟩,⟨(R Z2675 u124 124),(R Z7449 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨Z1336,Z5113,Z1336,Z1336⟩,⟨Z2166,Z6774,Z2166,Z2166⟩,⟨Z2869,(R (R Z7699 u35 35) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4733 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5465 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z6989,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),(R (R Z4843 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1759,Z5781,Z1759,Z1759⟩,⟨(R u113 Z2513 113),(R (R (R Z7298 u35 35) u80 80) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1195,Z4966,Z1195,Z1195⟩,⟨Z1976,(R Z6338 u80 80),Z1976,Z1976⟩,⟨Z2760,(R Z7476 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z547,Z4208,Z547,Z547⟩,⟨Z1381,Z5158,Z1381,Z1381⟩,⟨(R Z2210 u35 35),Z6842,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u113 Z2939 113),(R (R Z7735 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4753 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z5525,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z7054,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z87,Z3593,Z87,Z87⟩,⟨(R u84 Z1041 84),(R (R Z4863 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1840 u35 35),Z6002,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2532 49),(R (R Z7363 u35 35) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1228 84),Z5002,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2044,(R (R Z6458 u35 35) u99 99),Z2044,Z2044⟩,⟨Z2780,Z7547,Z2780,Z2780⟩⟩,⟨⟨Z566,Z4388,Z566,Z566⟩,⟨Z1407,Z5243,Z1407,Z1407⟩,⟨Z2243,Z6907,Z2243,Z2243⟩,⟨(R Z2995 u124 124),(R (R Z7773 u35 35) u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z780,(R (R Z4772 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1533 93),Z5599,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z7130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3682,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1119,(R (R Z4885 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u49 Z2588 49),(R Z7427 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,(R (R (R Z4020 u8 8) u72 72) u103 103),Z488,Z488⟩,⟨(R u93 Z1292 93),Z5040,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z6578 u35 35) u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z7649,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z590,Z4556,Z590,Z590⟩,⟨(R u60 Z1432 60),Z5294,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),Z6949,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7821,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5655 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z7192 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),(R (R Z4829 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7254,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z268 u8 8),Z3758,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1155,Z4927,Z1155,Z1155⟩,⟨Z1961,(R (R Z6258 u35 35) u99 99),Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R (R (R Z7455 u35 35) u80 80) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨Z1349,Z5136,Z1349,Z1349⟩,⟨Z2177,(R Z6786 u80 80),Z2177,Z2177⟩,⟨Z2878,Z7706,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4738 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5484 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),(R (R Z7004 u35 35) u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R (R Z4849 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z7309,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3861,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1199,Z4975,Z1199,Z1199⟩,⟨(R Z2000 u35 35),(R (R Z6366 u35 35) u99 99),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨Z2768,Z7505,Z2768,Z2768⟩⟩,⟨⟨Z554,Z4232,Z554,Z554⟩,⟨Z1386,Z5179,Z1386,Z1386⟩,⟨(R Z2214 u35 35),(R (R Z6851 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z2959 60),(R (R Z7739 u35 35) u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z724,(R (R Z4757 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z5534 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R Z7077 u80 80),Z2329,Z2329⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6050,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z7399 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1234 84),Z5006,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2067,Z6501,Z2067,Z2067⟩,⟨Z2784,(R (R Z7579 u35 35) u99 99),Z2784,Z2784⟩⟩,⟨⟨Z571,Z4462,Z571,Z571⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨(R u60 Z2248 60),Z6914,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3009 60),(R (R Z7778 u35 35) u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z787,(R (R (R Z4776 u8 8) u72 72) u103 103),Z787,Z787⟩,⟨Z1552,Z5604,Z1552,Z1552⟩,⟨(R u109 Z2361 109),(R (R Z7142 u35 35) u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3707,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1128,(R (R Z4892 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z6131,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2605 113),(R Z7431 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,(R (R Z4034 u8 8) u72 72),Z496,Z496⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨Z2133,(R (R Z6594 u35 35) u99 99),Z2133,Z2133⟩,⟨Z2847,(R (R Z7655 u35 35) u99 99),Z2847,Z2847⟩⟩,⟨⟨Z595,Z4616,Z595,Z595⟩,⟨Z1442,Z5419,Z1442,Z1442⟩,⟨Z2273,Z6961,Z2273,Z2273⟩,⟨(R u60 Z3062 60),Z7840,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4809 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5683 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2421 109),(R Z7196 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z971 84),(R (R Z4833 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1723,Z5748,Z1723,Z1723⟩,⟨(R u49 Z2495 49),(R (R Z7262 u35 35) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3763,Z281,Z281⟩,⟨Z1169,Z4931,Z1169,Z1169⟩,⟨Z1967,(R Z6302 u80 80),Z1967,Z1967⟩,⟨Z2734,(R (R (R Z7459 u35 35) u80 80) u99 99),Z2734,Z2734⟩⟩,⟨⟨Z533,Z4148,Z533,Z533⟩,⟨Z1357,Z5141,Z1357,Z1357⟩,⟨Z2183,Z6819,Z2183,Z2183⟩,⟨(R Z2888 u128 128),Z7716,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z682,(R (R Z4742 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1487 93),Z5510,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z7012,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1831,Z5864,Z1831,Z1831⟩,⟨Z2522,(R (R Z7334 u35 35) u99 99),Z2522,Z2522⟩⟩,⟨⟨(R Z322 u8 8),Z3874,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1205,Z4984,Z1205,Z1205⟩,⟨Z2031,Z6390,Z2031,Z2031⟩,⟨Z2772,Z7524,Z2772,Z2772⟩⟩,⟨⟨Z558,Z4316,Z558,Z558⟩,⟨Z1393,Z5213,Z1393,Z1393⟩,⟨Z2225,Z6857,Z2225,Z2225⟩,⟨Z2979,Z7748,Z2979,Z2979⟩⟩,⟨⟨Z747,(R (R Z4761 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1509 29),Z5540,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z7085,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4874 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1862,Z6070,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7408 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,(R (R Z3996 u8 8) u72 72),Z455,Z455⟩,⟨Z1242,Z5014,Z1242,Z1242⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6535 u35 35) u99 99),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2797,(R (R Z7597 u35 35) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨Z1416,(R Z5260 u103 103),Z1416,Z1416⟩,⟨(R u60 Z2252 60),(R Z6934 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3043 127),(R (R Z7784 u35 35) u99 99),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z796,(R (R Z4780 u8 8) u72 72),Z796,Z796⟩,⟨(R u29 Z1556 29),Z5610,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),Z7160,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3715,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1139,Z4904,Z1139,Z1139⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨Z2628,(R Z7438 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z501,Z4050,Z501,Z501⟩,⟨Z1321,(R Z5065 u103 103),Z1321,Z1321⟩,⟨Z2152,Z6728,Z2152,Z2152⟩,⟨Z2853,Z7668,Z2853,Z2853⟩⟩,⟨⟨Z605,Z4668,Z605,Z605⟩,⟨(R u84 Z1450 84),Z5434,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2283,Z6975,Z2283,Z2283⟩,(R u60 Z3066 60)⟩,⟨⟨(R u84 Z920 84),(R (R Z4815 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u64 Z1624 64),(R Z5717 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2452 64),Z7212,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z925 84),(R (R Z4820 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1653 u80 80),(R Z5725 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2466,(R (R Z7239 u35 35) u99 99),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z4910,Z1145,Z1145⟩,⟨Z1946,(R (R Z6198 u35 35) u99 99),Z1946,Z1946⟩,⟨(R u84 Z2667 84),(R Z7446 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨Z2162,Z6759,Z2162,Z2162⟩,⟨Z2859,Z7692,Z2859,Z2859⟩⟩,⟨⟨(R Z613 u80 80),Z4704,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5445,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),Z6985,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R (R Z4840 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1750,Z5775,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z7284,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3811,Z292,Z292⟩,⟨Z1190,Z4957,Z1190,Z1190⟩,⟨Z1973,(R Z6322 u80 80),Z1973,Z1973⟩,⟨Z2756,(R Z7468 u80 80),Z2756,Z2756⟩⟩,⟨⟨Z544,Z4170,Z544,Z544⟩,⟨Z1368,Z5150,Z1368,Z1368⟩,⟨Z2188,(R (R Z6839 u35 35) u99 99),Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z7730,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,(R (R Z4747 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1494 93),Z5519,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z7039,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R u49 Z2529 49),Z7350,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3881,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4995,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2038,Z6434,Z2038,Z2038⟩,⟨Z2777,(R (R Z7535 u35 35) u99 99),Z2777,Z2777⟩⟩,⟨⟨Z563,(R Z4340 u103 103),Z563,Z563⟩,⟨Z1402,Z5238,Z1402,Z1402⟩,⟨(R Z2240 u99 99),(R (R Z6892 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2992,(R (R Z7770 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4769 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),Z5568,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z7122,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1108,Z1108⟩,⟨(R Z1868 u99 99),(R Z6110 u80 80),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2576 49),(R Z7424 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,(R (R Z4014 u8 8) u72 72),Z475,Z475⟩,⟨(R u93 Z1281 93),Z5025,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6562,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2822 127),Z7638,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z584,Z4538,Z584,Z584⟩,⟨Z1425,Z5275,Z1425,Z1425⟩,⟨(R u60 Z2258 60),(R Z6941 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3055 60),Z7809,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4802 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5630 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z7188 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R (R Z4826 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5732,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7248 u35 35) u99 99),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1149,Z4919,Z1149,Z1149⟩,⟨Z1954,Z6222,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z7450 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,⟨Z1337,Z5116,Z1337,Z1337⟩,⟨Z2174,(R Z6782 u80 80),Z2174,Z2174⟩,⟨Z2870,(R (R Z7700 u35 35) u99 99),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4734 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R (R Z6992 u35 35) u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),(R (R Z4844 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1760,(R Z5792 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2514 113),(R Z7299 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1196,Z4968,Z1196,Z1196⟩,⟨Z1987,Z6350,Z1987,Z1987⟩,⟨Z2762,(R Z7480 u80 80),Z2762,Z2762⟩⟩,⟨⟨Z548,Z4212,Z548,Z548⟩,⟨Z1383,Z5161,Z1383,Z1383⟩,⟨(R Z2211 u35 35),(R (R Z6848 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2942 u125 125),(R (R Z7736 u35 35) u99 99),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4754 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5528,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R Z7068 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1843 u35 35),Z6030,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2549 113),(R (R Z7364 u35 35) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3980 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,Z5003,Z1229,Z1229⟩,⟨Z2047,Z6462,Z2047,Z2047⟩,⟨Z2781,Z7568,Z2781,Z2781⟩⟩,⟨⟨Z567,Z4416,Z567,Z567⟩,⟨Z1408,Z5245,Z1408,Z1408⟩,⟨Z2244,Z6909,Z2244,Z2244⟩,⟨(R Z2996 u124 124),(R (R Z7774 u35 35) u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z781,(R (R Z4773 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1534 93),(R Z5600 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z7134,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3683,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1120,(R (R Z4887 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u45 Z1873 45),Z6122,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),(R Z7428 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,(R (R Z4024 u8 8) u72 72),Z489,Z489⟩,⟨(R u93 Z1293 93),Z5043,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6582 u35 35) u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z7652 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z591,Z4572,Z591,Z591⟩,⟨(R Z1434 u20 20),Z5296,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2269,(R (R Z6950 u35 35) u99 99),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7824,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4806 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7193 u35 35) u80 80) u99 99),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z7258 u35 35) u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3759,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1158,Z4928,Z1158,Z1158⟩,⟨Z1962,Z6266,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R (R Z7456 u35 35) u80 80) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z4124,Z519,Z519⟩,⟨Z1354,Z5138,Z1354,Z1354⟩,⟨Z2178,(R Z6788 u80 80),Z2178,Z2178⟩,⟨Z2882,Z7707,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4739 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5490,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R (R Z7006 u35 35) u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R Z5824 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R (R Z7311 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨Z2001,Z6374,Z2001,Z2001⟩,⟨Z2769,Z7509,Z2769,Z2769⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨Z1389,Z5188,Z1389,Z1389⟩,⟨Z2218,(R (R Z6853 u35 35) u99 99),Z2218,Z2218⟩,⟨(R u60 Z2962 60),Z7741,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z729,(R (R Z4758 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),Z7082,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z6055,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7400 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3991 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1236,Z5007,Z1236,Z1236⟩,⟨Z2068,Z6503,Z2068,Z2068⟩,⟨Z2785,(R (R Z7588 u35 35) u99 99),Z2785,Z2785⟩⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨Z2249,Z6915,Z2249,Z2249⟩,⟨(R u127 Z3037 127),(R (R Z7779 u35 35) u99 99),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z789,(R (R Z4777 u8 8) u72 72),Z789,Z789⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z7147,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1131,(R (R Z4894 u8 8) u72 72),Z1131,Z1131⟩,⟨(R Z1920 u103 103),(R (R Z6134 u35 35) u99 99),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2612 113),(R Z7434 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z497,(R (R Z4036 u8 8) u72 72),Z497,Z497⟩,⟨Z1310,Z5062,Z1310,Z1310⟩,⟨Z2136,Z6662,Z2136,Z2136⟩,⟨(R u64 Z2849 64),(R (R Z7657 u35 35) u99 99),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z599,(R Z4644 u103 103),Z599,Z599⟩,⟨(R u84 Z1444 84),Z5422,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2275,(R (R Z6962 u35 35) u99 99),Z2275,Z2275⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R Z905 u20 20),(R (R Z4811 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5694,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7197 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R Z4834 u8 8) u72 72),Z979,Z979⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z7267,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨Z1172,Z4933,Z1172,Z1172⟩,⟨Z1969,(R Z6306 u80 80),Z1969,Z1969⟩,⟨Z2748,(R Z7461 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨Z2184,(R (R Z6820 u35 35) u99 99),Z2184,Z2184⟩,⟨(R Z2891 u128 128),Z7718,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z692,(R (R (R Z4743 u8 8) u72 72) u103 103),Z692,Z692⟩,⟨(R u93 Z1489 93),Z5511,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z7017,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1832,Z5954,Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z7335,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3875,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1210,Z4989,Z1210,Z1210⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨Z2773,(R (R Z7531 u35 35) u99 99),Z2773,Z2773⟩⟩,⟨⟨Z559,Z4328,Z559,Z559⟩,⟨Z1394,Z5222,Z1394,Z1394⟩,⟨Z2231,Z6863,Z2231,Z2231⟩,⟨Z2982,Z7749,Z2982,Z2982⟩⟩,⟨⟨Z748,(R (R Z4762 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1510 29),Z5549,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),(R (R Z7086 u35 35) u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨Z1863,Z6082,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7411 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,(R (R Z3998 u8 8) u72 72),Z459,Z459⟩,⟨(R u84 Z1245 84),Z5016,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6538,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u127 Z2815 127),(R (R Z7598 u35 35) u99 99),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z580,Z4528,Z580,Z580⟩,⟨(R u60 Z1417 60),Z5262,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),(R Z6936 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3044 127),(R (R Z7785 u35 35) u99 99),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4782 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1564 29),Z5615,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R (R Z7179 u35 35) u99 99),Z2382,Z2382⟩,Z3376⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u60 Z2645 60),(R Z7439 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,⟨Z1322,Z5069,Z1322,Z1322⟩,⟨Z2156,(R Z6749 u80 80),Z2156,Z2156⟩,⟨(R u64 Z2855 64),Z7670,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z606,Z4676,Z606,Z606⟩,⟨Z1451,Z5436,Z1451,Z1451⟩,⟨Z2286,Z6979,Z2286,Z2286⟩,(R u60 Z3067 60)⟩,⟨⟨(R u84 Z921 84),(R (R Z4816 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u64 Z1625 64),Z5718,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2453,Z7215,Z2453,Z2453⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30283 ok30283)
