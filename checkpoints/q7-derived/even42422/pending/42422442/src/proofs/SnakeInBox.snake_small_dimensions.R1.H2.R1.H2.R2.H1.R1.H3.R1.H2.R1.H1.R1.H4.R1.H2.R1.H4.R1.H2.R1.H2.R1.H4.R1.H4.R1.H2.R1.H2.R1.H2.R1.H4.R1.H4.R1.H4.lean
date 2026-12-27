import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s17931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822230220953321111580) (lf 57349) (lf 57349)) (node (lf 1515577) (lf 7674674278363839266836) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3178833)) (node (node (lf 13758472325) (lf 117653516058670) (lf 13758472325) (lf 13758472325)) (node (lf 57729259987013) (lf 9445705833427346587684) (lf 57729259987013) (lf 57729259987013)) (lf 16175177963) (lf 3473791)) (node (node (lf 12416393365) (lf 1008916276150272072) (lf 12416393365) (lf 12416393365)) (lf 62128917192781) (lf 69826975260727) (lf 1008905283517022260)) (node (node (lf 59926672416805) (lf 9002983960264349253640) (lf 59926672416805) (lf 59926672416805)) (lf 48933972287513) (lf 3244301) (lf 8855211858086892765208))) (node (node (node (lf 4630585349) (lf 963856087936139292) (lf 4630585349) (lf 4630585349)) (node (lf 11585104750432842235930) (lf 7969741127546529169444) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 7047258181) (lf 3178841)) (node (node (lf 13960085644) (lf 918833285130879028) (lf 13960085644) (lf 13960085644)) (node (lf 119310502125705) (lf 7231952430489609371686) (lf 119310502125705) (lf 119310502125705)) (lf 16175194347) (lf 918817891968114712)) (node (node (lf 14765236364) (lf 891820483057057819) (lf 14765236364) (lf 14765236364)) (lf 15101206729) (lf 16577798329) (lf 117658683621440)) (node (node (lf 61026184060967) (lf 7231871351402665394188) (lf 61026184060967) (lf 61026184060967)) (lf 761939) (lf 3375405) (lf 810731504266543128))) (node (node (node (lf 1105927) (lf 963856090620674076) (lf 1105927) (lf 1105927)) (node (lf 1614019) (lf 9076590807967389319204) (lf 1614019) (lf 1614019)) (lf 1892455) (lf 3539297)) (node (node (lf 99516339658901) (lf 131948912050230) (lf 99516339658901) (lf 99516339658901)) (node (lf 1663115) (lf 9445831935316424818726) (lf 1663115) (lf 1663115)) (lf 132507192074449) (lf 85766403702812)) (node (node (lf 1026919682161262724) (lf 9002677715489687502856) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 102762974726248130400632852) (lf 17248985325) (lf 1008922871206674499)) (node (node (lf 62126769446957) (lf 1153011673150554126) (lf 62126769446957) (lf 62126769446957)) (lf 6241820701) (lf 3473719) (lf 7822338305145354944536))) (node (node (node (lf 13490004103) (lf 94566456229932) (lf 13490004103) (lf 13490004103)) (node (lf 1630279) (lf 8707745998485074772004) (lf 1630279) (lf 1630279)) (lf 7584161865) (lf 3195253)) (node (node (lf 14429659283) (lf 1080976068271767616) (lf 14429659283) (lf 14429659283)) (node (lf 121509793800333) (lf 9445840952411284226104) (lf 121509793800333) (lf 121509793800333)) (lf 1675403390463279156) (lf 94568939257900)) (node (node (lf 7046897703) (lf 8560036922513145774088) (lf 7046897703) (lf 7046897703)) (lf 12617996333166656897094) (lf 70926084087873) (lf 6641530511643681980440)) (node (node (lf 93091568025198314593222676) (lf 9076536755975767752724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8657838173) (lf 3178821) (lf 7895981168451274506268)))) (node (node (node (node (lf 1106053) (lf 810733703289798684) (lf 1106053) (lf 1106053)) (node (lf 4362543159) (lf 9445561709443177447444) (lf 4362543159) (lf 4362543159)) (lf 1925351) (lf 3342673)) (node (node (lf 95118293049477) (lf 1008916274136809518) (lf 95118293049477) (lf 95118293049477)) (node (lf 57730333745223) (lf 9076843009546522525732) (lf 57730333745223) (lf 57730333745223)) (lf 16175177957) (lf 734172511369134104)) (node (node (lf 101715094446217) (lf 1008918475173527628) (lf 101715094446217) (lf 101715094446217)) (lf 1513271053890756680) (lf 13798732086116386390070) (lf 4496818230)) (node (node (lf 90673421238059478307651596) (lf 9445804897225986129928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12691792317210438467608) (lf 3375389) (lf 83567179055128))) (node (node (node (lf 4630683653) (lf 8265042150715703230492) (lf 4630683653) (lf 4630683653)) (node (lf 4094074925) (lf 9002758795676143108132) (lf 4094074925) (lf 4094074925)) (lf 7852564517) (lf 3293529)) (node (node (lf 1728659) (lf 1080962874132135988) (lf 1728659) (lf 1728659)) (node (lf 128106595131529) (lf 7674728331454972461094) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946257) (lf 1008895936929988632)) (node (node (lf 6510092313) (lf 1153035862406725659) (lf 6510092313) (lf 6510092313)) (lf 16309199059) (lf 16443580633) (lf 131952334995520)) (node (node (lf 61026049810447) (lf 6789194529629104635916) (lf 61026049810447) (lf 61026049810447)) (lf 680011) (lf 3506477) (lf 1080947480969265176))) (node (node (node (lf 4764852231) (lf 94562295332908) (lf 4764852231) (lf 4764852231)) (node (lf 46734412161093) (lf 7674674287159932289060) (lf 46734412161093) (lf 46734412161093)) (lf 7986798631) (lf 3178857)) (node (node (lf 117110136316053) (lf 1008922871206674486) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535388872717) (lf 8781478938181588418608) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856689) (lf 918820090991370268)) (node (node (lf 15436406946) (lf 7674584199774221926408) (lf 15436406946) (lf 15436406946)) (lf 134704470319301) (lf 17181802716) (lf 1008923970718318659)) (node (node (lf 3691421747) (lf 828759092217905166) (lf 3691421747) (lf 3691421747)) (lf 1843421) (lf 3391803) (lf 954846692342661144))) (node (node (node (lf 1006739467) (lf 8265105209906579554348) (lf 1006739467) (lf 1006739467)) (node (lf 12027736550504384708614) (lf 7969885242734605287460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257865) (lf 3211639)) (node (node (lf 1761415) (lf 1080980466318344256) (lf 1761415) (lf 1761415)) (node (lf 8707800064226900869260) (lf 9445777915210640457808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1675403389523623988) (lf 1008900880973979692)) (node (node (lf 7046832165) (lf 9445480638052814864392) (lf 7046832165) (lf 7046832165)) (lf 135804250415303) (lf 17248952545) (lf 7526974227183351070744)) (node (node (lf 134152768102564) (lf 7231871355800711905300) (lf 134152768102564) (lf 134152768102564)) (lf 8657838161) (lf 3293509) (lf 85765531222044)))) (node (node (node (node (lf 1204359) (lf 954848888547098652) (lf 1204359) (lf 1204359)) (node (lf 35737953542169) (lf 8560226080294565445652) (lf 35737953542169) (lf 35737953542169)) (lf 1990891) (lf 3473749)) (node (node (lf 1215997189164187654) (lf 1008922871206674478) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 57730333745221) (lf 6789194543922755797030) (lf 57730333745221) (lf 57730333745221)) (lf 132507057627309) (lf 89620398587928)) (node (node (lf 237595) (lf 1008923972731666518) (lf 237595) (lf 237595)) (lf 1712333) (lf 16577880279) (lf 123151745310774)) (node (node (lf 130304007577741) (lf 6789140486433576091660) (lf 130304007577741) (lf 130304007577741)) (lf 14564384921) (lf 3490077) (lf 1008889885857529880))) (node (node (node (lf 11074084997) (lf 8265060165114212745244) (lf 11074084997) (lf 11074084997)) (node (lf 4362543153) (lf 7231916400593078714404) (lf 4362543153) (lf 4362543153)) (lf 15638241477) (lf 3473755)) (node (node (lf 46732801155093) (lf 8265096207105371308084) (lf 46732801155093) (lf 46732801155093)) (node (lf 7969930299079227113608) (lf 9445669805729839185958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722695761) (lf 89620399243288)) (node (node (lf 1368227) (lf 1152996279987585032) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 17248886969) (lf 1008916278633300040)) (node (node (lf 1450033) (lf 792723697592205326) (lf 1450033) (lf 1450033)) (lf 1810635) (lf 3375413) (lf 954846689523925016))) (node (node (node (lf 13355786375) (lf 94562295398444) (lf 13355786375) (lf 13355786375)) (node (lf 97926681079912863791333380) (lf 8781478931584518651940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3211631)) (node (node (lf 117110136283269) (lf 954873077803057216) (lf 117110136283269) (lf 117110136283269)) (node (lf 100344237589254090412032012) (lf 9076680890955053170744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8892402629997261095088) (lf 963856087936163868)) (node (node (lf 3288653861) (lf 9002749773083725561864) (lf 3288653861) (lf 3288653861)) (lf 134704470204565) (lf 14093889002893577470062) (lf 1080987063388209219)) (node (node (lf 29140480991253) (lf 6493992585651732906004) (lf 29140480991253) (lf 29140480991253)) (lf 14832803997) (lf 3522875) (lf 8855446045267516456984))) (node (node (node (lf 9887652997285959254020) (lf 1080958477025542188) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 127008023060679) (lf 8560226089090658467876) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 3449251)) (node (node (lf 3825410069) (lf 117656200593472) (lf 3825410069) (lf 3825410069)) (lf 130855844004038) (lf 2007269) (lf 10939269166)) (node (node (lf 3825606665) (lf 8560081958509419560968) (lf 3825606665) (lf 3825606665)) (lf 1777753) (lf 3482023) (lf 8855139800492854706200)) (node (node (lf 31339772796967) (lf 9002758786880050085908) (lf 31339772796967) (lf 31339772796967)) (lf 140752589652176) (lf 3227975) (lf 954848888547033116)))) (node (node (node (node (lf 1335443) (lf 85770363125788) (lf 1335443) (lf 1335443)) (node (lf 12416614552) (lf 6789149506826970382372) (lf 12416614552) (lf 12416614552)) (lf 8929278100447367282850) (lf 3408215)) (node (node (lf 14027202701) (lf 98960341909556) (lf 14027202701) (lf 14027202701)) (node (lf 128106595147973) (lf 8560081975002093977638) (lf 128106595147973) (lf 128106595147973)) (lf 8855504637150434525356) (lf 83567178965016)) (node (node (lf 121506572181645) (lf 828743699054944276) (lf 121506572181645) (lf 121506572181645)) (lf 1843409) (lf 16577896633) (lf 112161125400640)) (node (node (lf 1062946280693858444) (lf 7969732107153134878732) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101272265) (lf 3309863) (lf 7379508360984463310872))) (node (node (node (lf 13221601413) (lf 8265096193911231774748) (lf 13221601413) (lf 13221601413)) (node (lf 565315) (lf 8560081973902582349860) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3408225)) (node (node (lf 117108257235091) (lf 112155286831158) (lf 117108257235091) (lf 117108257235091)) (node (lf 1663051) (lf 8781695105466144456742) (lf 1663051) (lf 1663051)) (lf 70926083956785) (lf 85766403637276)) (node (node (lf 99517413499013) (lf 7231790284410349322248) (lf 99517413499013) (lf 99517413499013)) (lf 64327403610133) (lf 1153056760913395896) (lf 1008918473160097859)) (node (node (lf 4362477615) (lf 936838887815544846) (lf 4362477615) (lf 4362477615)) (lf 6510321749) (lf 3506485) (lf 83571339952152))) (node (node (node (lf 1122313) (lf 954857684640202796) (lf 1122313) (lf 1122313)) (node (lf 7822338331541218279556) (lf 7305793448880598712356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781959) (lf 3457393)) (node (node (lf 7822230218758660702340) (lf 109959619084352) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100344827939109294114897932) (lf 9445705844422462865464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986913395) (lf 1080949679992627228)) (node (node (lf 3825606695) (lf 7231871349203642138632) (lf 3825606695) (lf 3825606695)) (lf 9003002018649834291348) (lf 2105473) (lf 131952335110256)) (node (node (lf 64324987297813) (lf 7674584206371291693076) (lf 64324987297813) (lf 64324987297813)) (lf 6510338135) (lf 3473729) (lf 6641602571436743295004))) (node (node (node (lf 13758472331) (lf 123151745204270) (lf 13758472331) (lf 13758472331)) (node (lf 8486466154191170060422) (lf 9076734923155465437220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857723322570) (lf 3359103)) (node (node (lf 3825410057) (lf 8265060189303468556360) (lf 3825410057) (lf 3825410057)) (lf 15973564614) (lf 16443547861) (lf 98966985687092)) (node (node (lf 10920724719606016802824) (lf 8707691939896383438856) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 53332287348809) (lf 3211529) (lf 774702703086764056)) (node (node (lf 11437512781245968695334) (lf 8781442893991406600212) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 827459) (lf 3391821) (lf 810733698457960476))))) (node (node (node (node (node (lf 90117) (lf 7896017197248293535772) (lf 90117) (lf 90117)) (node (lf 35737953558581) (lf 7969822183543728963604) (lf 35737953558581) (lf 35737953558581)) (lf 1892581) (lf 3211601)) (node (node (lf 11611119757) (lf 123151745286190) (lf 11611119757) (lf 11611119757)) (node (lf 40136939708425) (lf 8707908128071660404772) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 3506559)) (node (node (lf 12416393353) (lf 954875279644983372) (lf 12416393353) (lf 12416393353)) (lf 62128917192777) (lf 69826975162423) (lf 1008905279020490804)) (node (node (lf 59926672416781) (lf 9445705818034183798792) (lf 59926672416781) (lf 59926672416781)) (lf 53332287234073) (lf 3326221) (lf 774702707247513624))) (node (node (node (lf 1409392645) (lf 1008892084880932892) (lf 1409392645) (lf 1409392645)) (node (lf 4362575925) (lf 8560036937906308562980) (lf 4362575925) (lf 4362575925)) (lf 7852630117) (lf 3211609)) (node (node (lf 13960085640) (lf 954862082686713908) (lf 13960085640) (lf 13960085640)) (node (lf 128106595147913) (lf 8560118003799113007142) (lf 128106595147913) (lf 128106595147913)) (lf 16175194343) (lf 954852741401444376)) (node (node (lf 4362313753) (lf 936856480001851419) (lf 4362313753) (lf 4362313753)) (lf 16174948553) (lf 16577667257) (lf 117653516083264)) (node (node (lf 61026184060943) (lf 8781397853597086302220) (lf 61026184060943) (lf 61026184060943)) (lf 761931) (lf 3391789) (lf 83567179120664))) (node (node (node (lf 2617319431) (lf 8855446047466539712540) (lf 2617319431) (lf 2617319431)) (node (lf 1630403) (lf 9445525689442251440164) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3162467)) (node (node (lf 117108525703317) (lf 8456241206) (lf 117108525703317) (lf 117108525703317)) (node (lf 1679437) (lf 9445840942515679576102) (lf 1679437) (lf 1679437)) (lf 132507192074417) (lf 89620667170844)) (node (node (lf 3691372583) (lf 6125057697579801018376) (lf 3691372583) (lf 3691372583)) (lf 102762974708232082422267924) (lf 140753864851676) (lf 1080980469741125716)) (node (node (lf 7583834161) (lf 792724797103849486) (lf 7583834161) (lf 7583834161)) (lf 6241755165) (lf 3506487) (lf 8265060162915189489688))) (node (node (node (lf 10268778629) (lf 8265042159511796252716) (lf 10268778629) (lf 10268778629)) (node (lf 12027736550504451858498) (lf 9002893903664964468772) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 13282160193960349040712) (lf 3277173)) (node (node (lf 1253511) (lf 112158642372672) (lf 1253511) (lf 1253511)) (node (lf 130305886822541) (lf 9445624786226239815748) (lf 130305886822541) (lf 130305886822541)) (lf 1675403390463148084) (lf 900814494413422636)) (node (node (lf 7046750217) (lf 8707610875103090622472) (lf 7046750217) (lf 7046750217)) (lf 12618104422856315822162) (lf 1729453183866896480) (lf 702645108377616408)) (node (node (lf 101716973625493) (lf 9445471637450629873684) (lf 101716973625493) (lf 101716973625493)) (lf 70925010280529) (lf 3195205) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204357) (lf 85766202376220) (lf 1204357) (lf 1204357)) (node (lf 35737953558553) (lf 7969876226739257507860) (lf 35737953558553) (lf 35737953558553)) (lf 1990887) (lf 3375445)) (node (node (lf 112711552966797) (lf 109959619084334) (lf 112711552966797) (lf 112711552966797)) (node (lf 48933166964745) (lf 9445777891021384646692) (lf 48933166964745) (lf 48933166964745)) (lf 132507057823917) (lf 702645109250031640)) (node (node (lf 119307280490633) (lf 8855446078252865290324) (lf 119307280490633) (lf 119307280490633)) (lf 12396716473473078755400) (lf 13798732086116386258998) (lf 109962102112310)) (node (node (lf 90673421238059478307602444) (lf 738667307118739468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12691792317210304249880) (lf 3391773) (lf 918817891967942680))) (node (node (node (lf 4630814725) (lf 900805695837372444) (lf 4630814725) (lf 4630814725)) (node (lf 4094074909) (lf 9076545771971115532324) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 3359067)) (node (node (lf 1220629) (lf 98964502741044) (lf 1220629) (lf 1220629)) (node (lf 128107132035209) (lf 7969876236634862157862) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946225) (lf 1008889885857701912)) (node (node (lf 303139) (lf 1153040260453302299) (lf 303139) (lf 303139)) (lf 14295916691) (lf 16443580601) (lf 131948912074816)) (node (node (lf 61026049777679) (lf 9445561705045130936332) (lf 61026049777679) (lf 61026049777679)) (lf 1007691) (lf 3359023) (lf 83571339870232))) (node (node (node (lf 4765048839) (lf 1008900880973807660) (lf 4765048839) (lf 4765048839)) (node (lf 55531042086981) (lf 7969822192339821985828) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 3309929)) (node (node (lf 99516339626117) (lf 1008923970718318646) (lf 99516339626117) (lf 99516339626117)) (node (lf 59928820162573) (lf 9445561724836340236336) (lf 59928820162573) (lf 59928820162573)) (lf 141303419347121) (lf 954852741669879836)) (node (node (lf 126455045701766) (lf 7969732104954111623176) (lf 126455045701766) (lf 126455045701766)) (lf 117112149942421) (lf 16376496348) (lf 1080981565829988419)) (node (node (lf 1482805) (lf 936845484885409806) (lf 1482805) (lf 1482805)) (lf 15101304989) (lf 3440955) (lf 8265105198911463276568))) (node (node (node (lf 13557137547) (lf 963864886713696300) (lf 13557137547) (lf 13557137547)) (node (lf 14430052551) (lf 8560181053094384680996) (lf 14430052551) (lf 14430052551)) (lf 16175145161) (lf 3252619)) (node (node (lf 117657945915526) (lf 116556688949312) (lf 117657945915526) (lf 117657945915526)) (lf 8707854109071898132620) (lf 2007283) (lf 1008913530458210348)) (node (node (lf 3825508361) (lf 6789194527430081380360) (lf 3825508361) (lf 3825508361)) (lf 14564384967) (lf 3187075) (lf 7822122132363240767512)) (node (node (lf 134152768102548) (lf 7969741118750436147220) (lf 134152768102548) (lf 134152768102548)) (lf 106390194929471084095537232) (lf 3342661) (lf 85766202310684)))) (node (node (node (node (lf 1335431) (lf 963856087936057372) (lf 1335431) (lf 1335431)) (node (lf 3825639449) (lf 9445669795834234535956) (lf 3825639449) (lf 3825639449)) (lf 1925315) (lf 3490133)) (node (node (lf 148437156880390) (lf 1008923970718318638) (lf 148437156880390) (lf 148437156880390)) (node (lf 48933166948361) (lf 7231916401692590342182) (lf 48933166948361) (lf 48933166948361)) (lf 15906676941) (lf 83567380381720)) (node (node (lf 1286173) (lf 1080981566769725526) (lf 1286173) (lf 1286173)) (lf 16174948553) (lf 16577781975) (lf 131952334995510)) (node (node (lf 130303739076749) (lf 7231862344203410636812) (lf 130303739076749) (lf 130303739076749)) (lf 15101272277) (lf 3178789) (lf 1080947480969199640))) (node (node (node (lf 13221568645) (lf 8855355975473992138780) (lf 13221568645) (lf 13221568645)) (node (lf 8657575993) (lf 7305703376888051138596) (lf 8657575993) (lf 8657575993)) (lf 15638241445) (lf 3490139)) (node (node (lf 46732801187861) (lf 8265105214304626065460) (lf 46732801187861) (lf 46732801187861)) (node (lf 8560262138234951729288) (lf 8560262118987189125158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722499121) (lf 83571339976728)) (node (node (lf 1351717) (lf 6051198663690790535176) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 17248755897) (lf 109959619084355)) (node (node (lf 3288719405) (lf 828752495148040206) (lf 3288719405) (lf 3288719405)) (lf 1728715) (lf 3391797) (lf 963853888912883736))) (node (node (node (lf 1368199) (lf 1008900880973873196) (lf 1368199) (lf 1368199)) (node (lf 97926681115941660810297348) (lf 9002839860469435924516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 3260783)) (node (node (lf 6641530511650192507012) (lf 963880277192015936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100344827885064449117683724) (lf 9445615772429915291704) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9445818464107209818288) (lf 1008895937198424092)) (node (node (lf 3825524773) (lf 9445471630853560107016) (lf 3825524773) (lf 3825524773)) (lf 9003002018649834406084) (lf 14093889002893577470046) (lf 1080987068958376032)) (node (node (lf 31339638464533) (lf 6789140490831622602772) (lf 31339638464533) (lf 31339638464533)) (lf 1810637) (lf 3350935) (lf 1008889887871205400))) (node (node (node (lf 9887797112474035109892) (lf 98960341893166) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15503909063) (lf 8707800041680603316260) (lf 15503909063) (lf 15503909063)) (lf 16040960235) (lf 3187075)) (node (node (lf 5972893717) (lf 1080987063388209216) (lf 5972893717) (lf 5972893717)) (lf 13960298694) (lf 2007253) (lf 123156241842222)) (node (node (lf 7046897713) (lf 9445525674049088651272) (lf 7046897713) (lf 7046897713)) (lf 53332287348821) (lf 3514795) (lf 702645113209454616)) (node (node (lf 65424767508519) (lf 6789194534027151147028) (lf 65424767508519) (lf 65424767508519)) (lf 140752589619408) (lf 3260743) (lf 963856087935991836)))) (node (node (node (node (lf 7158066364012550996100) (lf 900805692213428252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499763) (lf 7231871364596804927524) (lf 499763) (lf 499763)) (lf 1876069) (lf 3424599)) (node (node (lf 14027202697) (lf 1008905279020384308) (lf 14027202697) (lf 14027202697)) (node (lf 110514274869385) (lf 9002803832771928522790) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 89620398735384)) (node (node (lf 10537304204) (lf 936830091722448916) (lf 10537304204) (lf 10537304204)) (lf 1974481) (lf 17249001705) (lf 112155286855744)) (node (node (lf 129753983254668) (lf 8560027917512914272268) (lf 129753983254668) (lf 129753983254668)) (lf 123709622395033) (lf 3375401) (lf 7527082313574408159256))) (node (node (node (lf 11074183301) (lf 954848891365916700) (lf 11074183301) (lf 11074183301)) (node (lf 581699) (lf 8707655926492527198244) (lf 581699) (lf 581699)) (lf 16443547845) (lf 3473761)) (node (node (lf 117108525670547) (lf 116553870213174) (lf 117108525670547) (lf 117108525670547)) (node (lf 7181279307) (lf 9003056034351061729318) (lf 7181279307) (lf 7181279307)) (lf 111225898279995991998988336) (lf 810737553593761820)) (node (node (lf 810742502000967812) (lf 7305577260705321746440) (lf 810742502000967812) (lf 810742502000967812)) (lf 64327135043605) (lf 1153055660596461752) (lf 112158642372675)) (node (node (lf 7583703087) (lf 972867685371379726) (lf 7583703087) (lf 7583703087)) (lf 6510321741) (lf 3359031) (lf 7822320290746845429784))) (node (node (node (lf 4899151881) (lf 963864884029161516) (lf 4899151881) (lf 4899151881)) (node (lf 8412634141899923931268) (lf 7674728330355460833316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 954875276826345536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 112713566560397) (lf 9445795916415010439224) (lf 112713566560397) (lf 112713566560397)) (lf 135256306770130) (lf 89620667678748)) (node (node (lf 3288653833) (lf 7305658325498614562824) (lf 3288653833) (lf 3288653833)) (lf 1761367) (lf 70927023743073) (lf 131949851967555)) (node (node (lf 93089501971846011145191444) (lf 7969732111551181389844) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8523620447) (lf 3506497) (lf 774704901438930972))) (node (node (node (lf 95118293049483) (lf 109955995140142) (lf 95118293049483) (lf 95118293049483)) (node (lf 1646665) (lf 9445669804630327558180) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3383707)) (node (node (lf 5972893705) (lf 8265096218100487585864) (lf 5972893705) (lf 5972893705)) (lf 1712209) (lf 16443547829) (lf 98966985769012)) (node (node (lf 10920940896786848202788) (lf 9445561702846107680776) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 53332287348761) (lf 3293449) (lf 7527046284777389129752)) (node (node (lf 1396180759429439538) (lf 9445525680646158417940) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 942183) (lf 3440973) (lf 810733699129049116))))) (node (node (node (node (node (lf 548869) (lf 8264952078723155656732) (lf 548869) (lf 548869)) (node (lf 3825655861) (lf 8781478922788425629716) (lf 3825655861) (lf 3825655861)) (lf 1925349) (lf 3244369)) (node (node (lf 13758603405) (lf 131948912050222) (lf 13758603405) (lf 13758603405)) (node (lf 48933703852103) (lf 8781695104366632828964) (lf 48933703852103) (lf 48933703852103)) (lf 15906726093) (lf 3539327)) (node (node (lf 14563877001) (lf 8265105227498765598796) (lf 14563877001) (lf 14563877001)) (lf 1513262256791060552) (lf 69826975031351) (lf 98966986276916)) (node (node (lf 90671650296583557193433100) (lf 9003056017858387312648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12691792317210438565960) (lf 3162383) (lf 810731499300438040))) (node (node (node (lf 2483134469) (lf 1080949679992602652) (lf 2483134469) (lf 2483134469)) (node (lf 4362575917) (lf 8707610890496253411364) (lf 4362575917) (lf 4362575917)) (lf 7315693637) (lf 3227993)) (node (node (lf 114361021595784) (lf 963869282075672628) (lf 114361021595784) (lf 114361021595784)) (node (lf 128107132035269) (lf 8707691956389057855526) (lf 128107132035269) (lf 128107132035269)) (lf 131957436268774) (lf 954846689523949592)) (node (node (lf 6509797401) (lf 972885277557686299) (lf 6509797401) (lf 6509797401)) (lf 5839167571) (lf 17248985321) (lf 123156241842240)) (node (node (lf 25841409253391) (lf 9002758782482003574796) (lf 25841409253391) (lf 25841409253391)) (lf 778315) (lf 3440941) (lf 963853888912801816))) (node (node (node (lf 4764803079) (lf 1008892086894460956) (lf 4764803079) (lf 4764803079)) (node (lf 1663171) (lf 7231952429390097743908) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3195235)) (node (node (lf 99516071190661) (lf 1080973869248479286) (lf 99516071190661) (lf 99516071190661)) (node (lf 44535388921925) (lf 7969822198936891752496) (lf 44535388921925) (lf 44535388921925)) (lf 141303419363505) (lf 85766403784732)) (node (node (lf 88859811120685952352403462) (lf 6493992579054663139336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 102762974726246480931749908) (lf 17181868268) (lf 116556688949315)) (node (node (lf 16174686381) (lf 882796790993436686) (lf 16174686381) (lf 16174686381)) (lf 15101305045) (lf 3522871) (lf 918817895323631640))) (node (node (node (lf 13490135177) (lf 8265060173910305767468) (lf 13490135177) (lf 13490135177)) (node (lf 12027736542807803314182) (lf 9445615761434799013924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175145191) (lf 3309941)) (node (node (lf 1761433) (lf 963886874261880896) (lf 1761433) (lf 1761433)) (node (lf 8707854109071898132676) (lf 9445669822222513602628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148) (lf 963864889196724268)) (node (node (lf 3825606693) (lf 9002758780282980319240) (lf 3825606693) (lf 3825606693)) (lf 12618104422856315822150) (lf 2105585) (lf 702645109048705048)) (node (node (lf 134702591025301) (lf 6494001592850987663380) (lf 134702591025301) (lf 134702591025301)) (lf 6510288977) (lf 3227973) (lf 774704906270769180)))) (node (node (node (node (lf 1335429) (lf 900805692213346332) (lf 1335429) (lf 1335429)) (node (lf 3825655833) (lf 7969885233938512265236) (lf 3825655833) (lf 3825655833)) (lf 1892547) (lf 3391829)) (node (node (lf 7527046286980775231620) (lf 1008918473160097838) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 48933703852101) (lf 9003074047650059616292) (lf 48933703852101) (lf 48933703852101)) (lf 16175177933) (lf 774708756306296856)) (node (node (lf 119309428007061) (lf 1008922873220038740) (lf 119309428007061) (lf 119309428007061)) (lf 14027432137) (lf 13798700558169410289718) (lf 109955995164726)) (node (node (lf 97318390243469) (lf 6051198665889813790732) (lf 97318390243469) (lf 97318390243469)) (lf 14564384981) (lf 3440925) (lf 954846689523777560))) (node (node (node (lf 9463472261) (lf 7822338307344378200092) (lf 9463472261) (lf 9463472261)) (node (lf 4094009373) (lf 9445480653445977653284) (lf 4094009373) (lf 4094009373)) (lf 15906709733) (lf 3391835)) (node (node (lf 29139004497941) (lf 8265042163909842763828) (lf 29139004497941) (lf 29139004497941)) (node (lf 128107668906121) (lf 8560172046994641551398) (lf 128107668906121) (lf 128107668906121)) (lf 62129856913489) (lf 1080953530968047640)) (node (node (lf 319523) (lf 1153040260453589080) (lf 319523) (lf 319523)) (lf 16309215443) (lf 16443449529) (lf 10939777088)) (node (node (lf 11142328842871013457958) (lf 738671705165299726) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 104576584825608356753915930) (lf 3408175) (lf 900803493190172696))) (node (node (node (lf 1122439) (lf 810742495222071340) (lf 1122439) (lf 1122439)) (node (lf 97926681115943860034904130) (lf 8560118002699601379364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040927463) (lf 3244397)) (node (node (lf 117108525670533) (lf 1080987063388209206) (lf 117108525670533) (lf 117108525670533)) (node (lf 59928551661581) (lf 8560226095687728234544) (lf 59928551661581) (lf 59928551661581)) (lf 141303419314353) (lf 954848888547205148)) (node (node (lf 126455045701766) (lf 8560027915313891016712) (lf 126455045701766) (lf 126455045701766)) (lf 134704738771141) (lf 70927023792239) (lf 117656200593475)) (node (node (lf 31339638579237) (lf 1071957873766367246) (lf 31339638579237) (lf 31339638579237)) (lf 14832804045) (lf 3473723) (lf 8855401009271242670104))) (node (node (node (lf 1155085) (lf 8855446056262632734764) (lf 1155085) (lf 1155085)) (node (lf 15503794375) (lf 8707755005684329529380) (lf 15503794375) (lf 15503794375)) (lf 1080992019110461640) (lf 3277175)) (node (node (lf 1253401) (lf 1008923970718318656) (lf 1253401) (lf 1253401)) (lf 8707854109071898083468) (lf 16443662517) (lf 1080958479508570156)) (node (node (lf 7046897701) (lf 7674638242969750470664) (lf 7046897701) (lf 7046897701)) (lf 16577650887) (lf 3318163) (lf 7895909108658213191704)) (node (node (lf 134152566636692) (lf 8560036929110215540756) (lf 134152566636692) (lf 134152566636692)) (lf 123709823844560) (lf 3162439) (lf 900805692213280796)))) (node (node (node (node (lf 1204363) (lf 1008892084880850972) (lf 1204363) (lf 1204363)) (node (lf 4362543129) (lf 9076897043945958047764) (lf 4362543129) (lf 4362543129)) (lf 1925283) (lf 3539285)) (node (node (lf 11879424137) (lf 1080987063388209198) (lf 11879424137) (lf 11879424137)) (node (lf 57730333810761) (lf 7674638259462424887334) (lf 57730333810761) (lf 57730333810761)) (lf 15906676909) (lf 810737553325326360)) (node (node (lf 1946329101) (lf 1080987064327864416) (lf 1946329101) (lf 1946329101)) (lf 1712329) (lf 135805928259798) (lf 10939777078)) (node (node (lf 96768634421388) (lf 7305649320498383061004) (lf 96768634421388) (lf 96768634421388)) (lf 14564368585) (lf 3260709) (lf 83571339804696))) (node (node (node (lf 10000375941) (lf 918820094346887196) (lf 10000375941) (lf 10000375941)) (node (lf 8657575985) (lf 7674638258362913259556) (lf 8657575985) (lf 8657575985)) (lf 16443613413) (lf 3318163)) (node (node (lf 86321931657363) (lf 8855446060660679245876) (lf 86321931657363) (lf 86321931657363)) (node (lf 8560262142083443769480) (lf 9002983976757023670310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 70926084153425) (lf 774708756574732316)) (node (node (lf 3557138469) (lf 6124985639985762959368) (lf 3557138469) (lf 3557138469)) (lf 64327403610181) (lf 15638143161) (lf 954875276826345539)) (node (node (lf 35737416622125) (lf 882795691481792526) (lf 35737416622125) (lf 35737416622125)) (lf 14765670602) (lf 3424565) (lf 1008889885857677336))) (node (node (node (lf 1630343) (lf 900814488306450476) (lf 1630343) (lf 1630343)) (node (lf 117111747322053) (lf 9076626836764408348708) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 1008916274136809536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100344827939109294114947084) (lf 9445624779629170049080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9445818463007429755056) (lf 1008892084880957468)) (node (node (lf 2617548809) (lf 6494001586253917896712) (lf 2617548809) (lf 2617548809)) (lf 9003002018649834406036) (lf 14093889002893577404510) (lf 123156242088032)) (node (node (lf 64325255864357) (lf 7231862348601457147924) (lf 64325255864357) (lf 64325255864357)) (lf 14832738461) (lf 3375425) (lf 1080947481909264408))) (node (node (node (lf 10537246859) (lf 1008905279020367918) (lf 10537246859) (lf 10537246859)) (node (lf 14430036103) (lf 8781587017975575740452) (lf 14430036103) (lf 14430036103)) (lf 15906726091) (lf 3219847)) (node (node (lf 48929945329673) (lf 123153758814272) (lf 48929945329673) (lf 48929945329673)) (lf 15973613770) (lf 2007221) (lf 123151745310766)) (node (node (lf 7046832137) (lf 7969822176946659196936) (lf 7046832137) (lf 7046832137)) (lf 48934106603593) (lf 3547567) (lf 6641602569237720039448)) (node (node (lf 65424633258023) (lf 7231916391796985692180) (lf 65424633258023) (lf 65424633258023)) (lf 843877) (lf 3293511) (lf 1008892084880785436)))) (node (node (node (node (lf 1089541) (lf 918820090991345692) (lf 1089541) (lf 1089541)) (node (lf 417835) (lf 7305658340891777351716) (lf 417835) (lf 417835)) (lf 7315726437) (lf 3490135)) (node (node (lf 11812307080) (lf 98964502659124) (lf 11812307080) (lf 11812307080)) (node (lf 128107132035271) (lf 9076590809066900946982) (lf 128107132035271) (lf 128107132035271)) (lf 69826572574767) (lf 83567380529176)) (node (node (lf 120956816359564) (lf 936830094608564244) (lf 120956816359564) (lf 120956816359564)) (lf 15101206733) (lf 17249001657) (lf 116559171977280)) (node (node (lf 26941189349415) (lf 9445471633052583362572) (lf 26941189349415) (lf 26941189349415)) (lf 14564270233) (lf 3424553) (lf 8264952076524132401176))) (node (node (node (lf 13221666949) (lf 8265105201110486532124) (lf 13221666949) (lf 13221666949)) (node (lf 614467) (lf 8781442902787499622436) (lf 614467) (lf 614467)) (lf 16443547813) (lf 3490145)) (node (node (lf 117110136283283) (lf 117653516058678) (lf 117110136283283) (lf 117110136283283)) (node (lf 1679563) (lf 9445777892120896274470) (lf 1679563) (lf 1679563)) (lf 111225898279994892218925104) (lf 810733699330375708)) (node (node (lf 1026919682631049378) (lf 7969660047360073564168) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 102762974726248130400632900) (lf 1040507) (lf 963886874261880899)) (node (node (lf 62126769446959) (lf 1044925280483049486) (lf 62126769446959) (lf 62126769446959)) (lf 6510321693) (lf 3408183) (lf 8265042148516679974936))) (node (node (node (lf 9740205143286557491204) (lf 1008900880973955116) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412670170696942895236) (lf 7969876235535350530084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3539313)) (node (node (lf 7822230220957885309060) (lf 963882476215304256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 130306155323589) (lf 9445804923614265196600) (lf 130306155323589) (lf 130306155323589)) (lf 2007157) (lf 85770363232284)) (node (node (lf 7046832167) (lf 7674593206973476683784) (lf 7046832167) (lf 7046832167)) (lf 65426915254343) (lf 70927023743041) (lf 6346382606463792283672)) (node (node (lf 93091568025198314593337380) (lf 8560027921910960783380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523604055) (lf 3522881) (lf 774704902110019612))) (node (node (node (lf 10537246853) (lf 112155286831150) (lf 10537246853) (lf 10537246853)) (node (lf 44535120453701) (lf 8560262117887677497380) (lf 44535120453701) (lf 44535120453701)) (lf 62129722466349) (lf 3408255)) (node (node (lf 5973155865) (lf 8265105225299742343240) (lf 5973155865) (lf 5973155865)) (lf 53331750395977) (lf 16443416757) (lf 963869287243235380)) (node (node (lf 3154485291) (lf 9445669789237164769288) (lf 3154485291) (lf 3154485291)) (lf 53332287332425) (lf 3326217) (lf 7895981166252251250712)) (node (node (lf 1396180759429439526) (lf 7231952420594004721684) (lf 1396180759429439526) (lf 1396180759429439526)) (lf 843843) (lf 3457357) (lf 7379508363183486566428))))) (node (node (node (node (node (lf 548871) (lf 8855247889082935050268) (lf 548871) (lf 548871)) (node (lf 31339772813337) (lf 9076626827968315326484) (lf 31339772813337) (lf 31339772813337)) (lf 1876131) (lf 3260753)) (node (node (lf 13758734477) (lf 8456241198) (lf 13758734477) (lf 13758734477)) (node (lf 57729796874311) (lf 9003056033251550101540) (lf 57729796874311) (lf 57729796874311)) (lf 15906726061) (lf 3211649)) (node (node (lf 14564139161) (lf 8855446073854818779212) (lf 14564139161) (lf 14564139161)) (lf 1513271052884082760) (lf 13798732086116386390102) (lf 10939269174)) (node (node (lf 90673421238059478307651620) (lf 9445777875628221857800) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12691760790363645214744) (lf 3244303) (lf 83566507966488))) (node (node (node (lf 4630618117) (lf 85770363207708) (lf 4630618117) (lf 4630618117)) (node (lf 4362575901) (lf 8781397866791225835556) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 3277145)) (node (node (lf 1220755) (lf 1008905279020466228) (lf 1220755) (lf 1220755)) (node (lf 119310502109321) (lf 9445561719338782097446) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 963853888912908312)) (node (node (lf 6510092317) (lf 1153029265336860699) (lf 6510092317) (lf 6510092317)) (lf 14430150867) (lf 17248985273) (lf 123151745310784)) (node (node (lf 61026049810471) (lf 9445480640251838119948) (lf 61026049810471) (lf 61026049810471)) (lf 778267) (lf 3457325) (lf 1008889885857595416))) (node (node (node (lf 2617368583) (lf 1080949680932519964) (lf 2617368583) (lf 2617368583)) (node (lf 1728707) (lf 7305739405685070168100) (lf 1728707) (lf 1728707)) (lf 7986798663) (lf 3260771)) (node (node (lf 117108257235077) (lf 1008918473160097846) (lf 117108257235077) (lf 117108257235077)) (node (lf 59928820162629) (lf 8560118009296671146032) (lf 59928820162629) (lf 59928820162629)) (lf 132507057856721) (lf 900805692213452828)) (node (node (lf 11208507526) (lf 6789140484234552836104) (lf 11208507526) (lf 11208507526)) (lf 102762974726248130400518164) (lf 17181868252) (lf 1008923975214694486)) (node (node (lf 16107577516) (lf 936839987327189006) (lf 16107577516) (lf 16107577516)) (lf 15101305037) (lf 3359035) (lf 8265096191712208519192))) (node (node (node (lf 900803497552822404) (lf 8265096202707324796972) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 98531217821732469624815622) (lf 7674737337554715590692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789404873) (lf 3162487)) (node (node (lf 1761427) (lf 1008922871206674496) (lf 1761427) (lf 1761427)) (node (lf 8117504253868195217548) (lf 9445669823322025230406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13724904574675183108148) (lf 1008900885470511148)) (node (node (lf 3288637449) (lf 9076545756577952743432) (lf 3288637449) (lf 3288637449)) (lf 12618104422856248672326) (lf 2105569) (lf 7379400274593406222360)) (node (node (lf 101167217803412) (lf 6789149498030877360148) (lf 101167217803412) (lf 101167217803412)) (lf 8657838169) (lf 3260741) (lf 810733698323693596)))) (node (node (node (node (lf 1138823) (lf 918820090991263772) (lf 1138823) (lf 1138823)) (node (lf 4362543157) (lf 7969930269934786052116) (lf 4362543157) (lf 4362543157)) (lf 1892515) (lf 3424597)) (node (node (lf 148435076464646) (lf 963886874261880878) (lf 148435076464646) (lf 148435076464646)) (node (lf 57729796874309) (lf 9445804912619148918820) (lf 57729796874309) (lf 57729796874309)) (lf 16175177901) (lf 774702703288090648)) (node (node (lf 972878684850651272) (lf 8855446079352376918102) (lf 972878684850651272) (lf 972878684850651272)) (lf 16174948557) (lf 13798732086115580952630) (lf 123156241842230)) (node (node (lf 130304007577765) (lf 6125057699778824273932) (lf 130304007577765) (lf 130304007577765)) (lf 14564384969) (lf 3473693) (lf 963853888912736280))) (node (node (node (lf 10000343173) (lf 7896125283639350624284) (lf 10000343173) (lf 10000343173)) (node (lf 8657575997) (lf 6789194542823244169252) (lf 8657575997) (lf 8657575997)) (lf 16443580645) (lf 3440987)) (node (node (lf 46731190542357) (lf 8265060178308352278580) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560262142083443769540) (lf 9445624769733565399078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856913457) (lf 1080947480969371672)) (node (node (lf 1351843) (lf 6051162634893771505672) (lf 1351843) (lf 1351843)) (lf 14430134419) (lf 17248887001) (lf 8456265792)) (node (node (lf 11142328842871013457934) (lf 747687700647411726) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1810643) (lf 3457327) (lf 918817891968090136))) (node (node (node (lf 11208302727) (lf 8264952087519248678956) (lf 11208302727) (lf 11208302727)) (node (lf 97926090784102505085681668) (lf 8707691955289546227748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577798375) (lf 3309933)) (node (node (lf 117110136348821) (lf 123153758814262) (lf 117110136348821) (lf 117110136348821)) (node (lf 100344827939109294114947140) (lf 9445777897618454413360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132506789224625) (lf 963859940924637212)) (node (node (lf 126455045701766) (lf 8707601867903835865096) (lf 126455045701766) (lf 126455045701766)) (lf 134704738771093) (lf 115457138711704186634747998) (lf 1080987066810892384)) (node (node (lf 31339638579221) (lf 6125057704176870785044) (lf 31339638579221) (lf 31339638579221)) (lf 1810645) (lf 3506491) (lf 963853891597418520))) (node (node (node (lf 42334217805837) (lf 1008900882987483180) (lf 42334217805837) (lf 42334217805837)) (node (lf 13490512007) (lf 7969930278730879074340) (lf 13490512007) (lf 13490512007)) (lf 1925227) (lf 3309943)) (node (node (lf 1677893641) (lf 1080981565829988416) (lf 1677893641) (lf 1677893641)) (lf 16040730827) (lf 16443662549) (lf 10939187246)) (node (node (lf 7046733833) (lf 7969786148149640167432) (lf 7046733833) (lf 7046733833)) (lf 1108004270019068102) (lf 3449251) (lf 8264843990133075312664)) (node (node (lf 1098979476296204436) (lf 8781397857995132813332) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 140752589652184) (lf 3211591) (lf 918820090991198236)))) (node (node (node (node (lf 1335435) (lf 1080949679992520732) (lf 1335435) (lf 1335435)) (node (lf 12416622745) (lf 6494001601647080685604) (lf 12416622745) (lf 12416622745)) (lf 1990819) (lf 3359063)) (node (node (lf 14026907785) (lf 123153758814254) (lf 14026907785) (lf 14026907785)) (node (lf 48933703852041) (lf 7969786164642314584102) (lf 48933703852041) (lf 48933703852041)) (lf 15906480301) (lf 83567380447256)) (node (node (lf 85837127663780156267462668) (lf 882780298318929928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16175079633) (lf 16577896681) (lf 109962102112320)) (node (node (lf 129754184655012) (lf 7674584201973245181964) (lf 129754184655012) (lf 129754184655012)) (lf 14564368537) (lf 3227943) (lf 810731500105793560))) (node (node (node (lf 11074117765) (lf 7896161312436369653788) (lf 11074117765) (lf 11074117765)) (node (lf 11806492703664571351088) (lf 7969786163542802956324) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15906676933) (lf 3375457)) (node (node (lf 99516071190675) (lf 1008905281033994292) (lf 99516071190675) (lf 99516071190675)) (node (lf 8560262142083443753096) (lf 9445705834526858215462) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129454063665) (lf 89620667023388)) (node (node (lf 88255274414894044026257412) (lf 6789068426640514777096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 48933972254741) (lf 1153056760913527000) (lf 963882476215304259)) (node (node (lf 62125695688749) (lf 891802890870751246) (lf 62125695688749) (lf 62125695688749)) (lf 1810525) (lf 3473717) (lf 1080947480969347096))) (node (node (node (lf 13356032135) (lf 918828887084367916) (lf 13356032135) (lf 13356032135)) (node (lf 8412670172896167502018) (lf 9445561718239270469668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 3375473)) (node (node (lf 7822230220957885309074) (lf 1080973869248479296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100344827939107644646129676) (lf 9445669815625443835960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1990771) (lf 1080953531236483100)) (node (node (lf 7046750245) (lf 6789149491433807593480) (lf 7046750245) (lf 7046750245)) (lf 9002984002601856041108) (lf 14093884496544902529118) (lf 123153758814275)) (node (node (lf 64325255864341) (lf 7305649324896429572116) (lf 64325255864341) (lf 64325255864341)) (lf 1810589) (lf 3408193) (lf 774704900902060060))) (node (node (node (lf 11610988683) (lf 4295409710) (lf 11610988683) (lf 11610988683)) (node (lf 15503777927) (lf 9002947946860493013028) (lf 15503777927) (lf 15503777927)) (lf 16040943819) (lf 3416479)) (node (node (lf 48932092846101) (lf 131949851967552) (lf 48932092846101) (lf 48932092846101)) (lf 15973613766) (lf 16443416757) (lf 131952334995502)) (node (node (lf 7046897673) (lf 8560117987306438590472) (lf 7046897673) (lf 7046897673)) (lf 48934106603545) (lf 3178761) (lf 774702702415675416)) (node (node (lf 1396146674501828646) (lf 8560081965106489327636) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 942181) (lf 3375437) (lf 85770363060252)))) (node (node (node (node (lf 872488965) (lf 954848888547180572) (lf 872488965) (lf 872488965)) (node (lf 417819) (lf 7674593222366639472676) (lf 417819) (lf 417819)) (lf 7852597349) (lf 3539287)) (node (node (lf 13959790728) (lf 900818886352961588) (lf 13959790728) (lf 13959790728)) (node (lf 128107668906183) (lf 9445525690541763067942) (lf 128107668906183) (lf 128107668906183)) (lf 13503584177088541573222) (lf 900803493190197272)) (node (node (lf 14765236372) (lf 792723697592205339) (lf 14765236372) (lf 14765236372)) (lf 16174948557) (lf 16577798361) (lf 116553870237760)) (node (node (lf 26941189316623) (lf 6789149493632830849036) (lf 26941189316623) (lf 26941189316623)) (lf 8265118743802991411352) (lf 3457321) (lf 8855247886883911794712))) (node (node (node (lf 13221798021) (lf 8855401011470265925660) (lf 13221798021) (lf 13221798021)) (node (lf 680003) (lf 9002803831672416895012) (lf 680003) (lf 680003)) (lf 15369543845) (lf 3514795)) (node (node (lf 86321931657349) (lf 123151745286198) (lf 86321931657349) (lf 86321931657349)) (node (lf 1925323) (lf 9445804913718660546598) (lf 1925323) (lf 1925323)) (lf 132507192107185) (lf 89620667088924)) (node (node (lf 1026915284114751620) (lf 8559955857719852957704) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 102762089264516544363790356) (lf 1007731) (lf 1008922875703066708)) (node (node (lf 4362477613) (lf 1062939679260966926) (lf 4362477613) (lf 4362477613)) (lf 6241820749) (lf 3424567) (lf 8855337958876459368472))) (node (node (node (lf 10268778631) (lf 1080958476085624876) (lf 10268778631) (lf 10268778631)) (node (lf 8412670172895966150788) (lf 8560172045895129923620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3178869)) (node (node (lf 1253523) (lf 1008918473160097856) (lf 1253523) (lf 1253523)) (node (lf 114912724033677) (lf 9445831945212029468728) (lf 114912724033677) (lf 114912724033677)) (lf 1675403390463279188) (lf 94568939110444)) (node (node (lf 3825524745) (lf 7969741112153366380552) (lf 3825524745) (lf 3825524745)) (lf 103367511432038939215151174) (lf 70927023611969) (lf 702645107840745496)) (node (node (lf 93091568025198314593337364) (lf 8707601874500905631764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1843297) (lf 3547567) (lf 7822194192156302082076))) (node (node (node (lf 11610988677) (lf 116553870213166) (lf 11610988677) (lf 11610988677)) (node (lf 48933166964805) (lf 9002983975657512042532) (lf 48933166964805) (lf 48933166964805)) (lf 110016382146554406048989228) (lf 3441023)) (node (node (lf 10268876937) (lf 8855446071655795523656) (lf 10268876937) (lf 10268876937)) (lf 62127843418185) (lf 2023543) (lf 963869282075697204)) (node (node (lf 1417261) (lf 8560262102494514708488) (lf 1417261) (lf 1417261)) (lf 53332287332377) (lf 3178765) (lf 8264916047727113371672)) (node (node (lf 1396180759362289702) (lf 7305739396888977145876) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 942187) (lf 3490125) (lf 7527082315773431414812))))))
set_option maxRecDepth 524288 in
private def p17931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14845378a7b14f219141ae85ed0ce618845ad4359809a29241ac89488a0f29241acc05316ad03de1fa826481c3141c4a48a7106b20a8c07085350a4214ac5378a7914ee13640818067006600bc2fa8a5b13b217a419b84270c6a199426f40e18546292414f8a6f01c2019c019802f14b6276419b80f70f7613cc3cc40e188a2090c151827906da29e414f8a6f14920d6c07680ff01c227642cb8a1f167e1124385870d0c52018c0ac8a5b003628d421882c108da130c17a459782622bfa048c5970121178e07f806686b3141c4a48a7114ce0d6429a85210a5629bc53c8a7709b2040c0a58a1f00962d2c2f786750bc619842fa80670552296c213833509bd17d600e8033168e296a1acca6714922db423482ad14de033450f80fd14de2dac52485f514de292428d8a7b07e608cc1f387b486af0d5c1d783588c530cdc01483870c4618a433a86350bc619bc12983f70a192db65338b6b14922db4537814b143e019c01789d901ee1e6428b85f58bea29e25b6c23b0a3e14a453c8a7709b2019c00e8033005e296c4ec842703ae0cec1298b0709c92dae52480ed020a03fc537814b143e17d453c806516d517d6225804b06ba07cc2fa8b4a96d727645378a490a36145c53d83f314ee07bc1f381d7115917d62fa85ed0c6a19cc33786210a1a2c7c26c8a770a4a29ea5b4c02f00cd1e664ec8a4914ee07bc0eb879896cf03cc4ec4b6581e629ba5b1c35b01d50976120825c96c300bc07889d896bf0f4408e4b518bc619d40258b5096bb0ecc1b74b5782be287a170c24100720b825a9c2bd05e91426297851f0a5229ec53c8a770a9a13642844b3f83e60db453c488b8bc60cdc33a8623071515e6238847e853f1144121829f167d0b86171825a85b70b8416d83b486d3090c227829f06d1141e538857907ea0fdc20d8b5314f22d745398b57149214d4298852b029629bc53d8a77143e109c0218a5b0a0e11442268a6714ea2d2c1ae854d1115141e0ad8a350992010c236829914ce2d2c1ae85f50c6a19bc283854d15e629d25aec42314ee14ac5ab8a4896b703ec58fc3e70711222e2fa888b0a0d19160228b4a8af329c4322842d16ae292429a852b14de29dc0a58a1f0086056c51a84c90af2296c58f8a6708a20a642364b1f96a629e45ab8a490296287c22480430a5629dc26c853114f614d45378b4b06ba2c7c2fa844d0c6a29d4337854d0a0d15e60108579168d2d5e0af8b558296287a5a9c44f16a5222e31a866e8c8b19142288b5514f22d5c50f844902be056c5248a350a6a14c42958a6f14f629dc26c8b5d14b60a64218846d16b6130c0a18a750a9a222a5aec021066a2d1c26f8b07960e17a25adc4d9048609e4287835b16b3137c286865f0ce6199a5abc64508a203325aac45116a714845aa447988f210622bcc5e30cea15e407d805c8c8b29cc533823b163e1104229844d089e287c53a8a79025a057c2388a490a6a14c42958a6f14f629dc1ae854d09b2191258fc04516ae29bc5a98a490a4214ac53c8a77169613642f786750cc2137c2708333066a0ce40e58a5b13b200f458f4b578a6a2d565248b5382be033450f4b518bde1662287c3330a1d2d3e0808b0c963f040459a450f866a0ce452d8b1f13b111e615f84788a17143c1fd850a969b00845a34b4b8476111c1ae826696930584524434f869e079406c456b8ad61782208c41109492d1e11c8427066a094a590c24305362c825a2c33704a50d3621d834d16452bd61208af48af718d42bd4b43820a013403345978b2e2d063358586967f0dac13c4b3d84d60dba57fc05715fd030e06183d106a90c5e18b83f08c8b100428386450cea19a259dc12f006e04ea59cc213040a083c3d14b37857a0bca597c0a701a5169e32d85a695e711cc25244058806101425241af835e14f457945a3965e168a59ac0a701b12cbe33b867c817702ec59745d18d0a08842ef85d0966707ec598c67f0b7f19c42df4b2f87a2047a596c32909b52cae2f78b298cea19822b5c56b0bda09922ccc44b04cb08ec13244e7885204dc27385950adb195433142698b3215b42fa8268964f15ac2f68264964b2c74300460f8ce2183a591c241054e2c86019825c963f00f412e425184720942131c23b04c52c7633985ec851f08e4210828f04a12c6e07983370f8d0b9e15e82e6963313f42a34b17814e035216cc4f909de1062169c2d307460b6258ac3b906fa0faa589c3cf09e6152a06ec3d30a91035e06b800b01b92c4601e8258961f2bbc31b436986d209e20a5c13108a6052a586c0a701d52c2e19383b496130f341da4b078ada1992313c43f007e096a22dc6350bd1053e32a8626829b116c0a640cd8262053a063c0cd0176006a05cc0b9018e006a575c3d115d52c160988afe9607179433585808c9b19ac3264b018cea178a57fc45d0299185e33d86168c3b19dc2d1461b8c7e18722b7c56f0c3519e630e863f0b850f562f186750c45022e1ea808a8cb30f5c0904657897619e433d86568ae315c432c4afd892e152a2c5c6770b1516ce33b85b295f70c941b140c18182047a57cc1c903f52bde064810e95eb10ec12e45dd8d0a08dc2bac5750bb9190e2b5864308012bce2aa86810b5f196c2d745ab8cf616aa578c32706a92bbe33d867895db19e433d85d48117022c09045738ae61642575c0c3023d) (ReplayFast.packedGroup 6 0x2c040a789cf04ce0e2c50d833304b904b6038829502c2289c25688d704122312048c9bd1446266c2558a85008e01a40d580910259171e3b881270f6d171614a828514d5117622e827889cf114413c44ab944629ac0f9836d15110d3e21183ec825704ac27342538482094a086c10d069d114e2268452830712ac0c145bb898a129209bc12b026d045e0888116849b08e4126424f8472093a0a2c20315f104b609681448aa314f42a845578a7a155a2a9c53d0aa5153e29e854e8aab14f42aa42678522099a2dac5df0b89127e31f849e8b3f18fc31e459d8c7e184a2ccc63f0bfd160e2e985828afb174c2be45918cb617f22c3c65b0b3d160633885b48af319c42ce44718cee11c2223c677088d143e33b85f88a0f19ec283450d8cf616ea285c66b0c090eb631783ac8a1318c41d645078c560eb224fc633075911c631683ac8443172c11044498b9a0882223c5c90441012e0258598866309045884149826205220a0c12f028104f6097813c827f04bc09f42598482096212fc24104bd09e61218278848f091c198413b825e04ea12dc24104b5095e120825686db11641b6441b8482189a1c3c3d315f90b7e024804b135d094e16f825a80e301c45338253009226e21a6c0df003501c62cb807081c310942f04071943e111c03880e0851301345a740e181c2111c02682891492106c4ec834d06d62d92144c0e101da111c0268b6100cd03862cb8289070e0dac53784491492111c081804d01c2019c20d8033005a276452d8997066e0a4408a87bb16be1d9a224c49f01c10e1e50f8289088e03845a4834d809a040c033800b01d50a261a6844700e30a24026826b161a09ec07084470536296c2108445054229bc4ec82670bd218d43258463094e1794335858102ba28d401489b9088e02544cb8069022a01c40bf81c6869b165c50f428981c2111c0818b4884d30ec417a4267805209a2129c38704a629bc5b380a7088e01341a680e114ce094c5378289070e03b4221823b012a2d8c4cb89b90a1e099a211c3b105e50d3621180e102ba28d2129ca67088e0384286825285c310dc17042538a0e0d340708a67088608ec223844913b2142c52d80290a5a094c53b43898b22088431f85ce869b111c070841f084229dc1a68a5a870f111c28480ff0a0e108c0708a6708e229bc14484470a1200bc221823b009a029c5b182670bda19cc310838707120ccc58b8b4f02ba28d41f3809514f6048428e83af06dd1466034808e88e31424224c447005e11c450f8449149201345a1838f169d143e03485f10cd6161c04745098a0e111c0818a670a120dc42388a1f0a0e2764223850f14f2147428c8a7b14ee0ce42bc8a35012a0fcc4cb83e7022a1f1c5af876e8af30574070450f81c20a241ae8b4b0bda19cc3108387067229dc2938b1f14f50bae15e82ea8a13111c53780e114ce1424286c2810a16296a284ca6f14ce276422380e1088608ec2848a77083e142c52d802904a70cec129450b80660a9c5a145098a5a141a129c253164e17820a3c131028d141e52480e108e2127e0b08a1e88e304c4223804d028d11be325846288930584070444781c225240b18423943e014e0988053028d0da633b860c84d308e42108b44829b08e4129414b80a604c40a640e194e2038413d8269029614d4298852b14de29ec02a83691292106c08189d900ce00cc52d835707e60f9c58d436984d2038413d8a7108a2090c0a5852b14ee148453c84d906d211242988a7b0a6a29bc1498a5b0862143c23684a702b628d426184c914ea29cc238854d0846127c26f8b290ca1106e0848b68853f015414f436d848601541b6436994e209a42288a1f00ae03320a5ca7104d2114412180e104f629240a58a1f08de014413c835b167e0da45378447083610c42178a5b14ee0cd42838a7909b211245ac44479492052c50f826914e21144070827b048611bc0288279167e0d6c2838a79089205642368a35094e132426184cd14e629d453d84710a9a142c223849e8a0f09a4070827b14e21144121846f00a20db61b6827886d329240a58a1f04d229c422880e104f6090c237805104f22cfc1ad836914f211242948a7709b2143433486750cc2171c0858a5b13b2075c2c2446f829617d450f44478cda1954329414b94e209a402b814a84d309a4223804d1291114e261846c888f09a453380e114e20a2c53785350a0d09a653380e104f629c4134853514de0a2c13f894914b600cc200c10300cd09a6533823b01c209ec5388a49080229bc13f8a5b0862111c4dc804908de11b42208453089a113c50f8a7514f204b40d5835d03e609a40a2446f89860bda223ca71149228d42378453088d11be51a8a49019a111e0ac8a1e8803292453380e104f629c428f852914f229dc22384d90af225243148a35021627640eb85c714b6161432f86730cce1004229844d143e29d40f98508880314a453b81d714ce147c53c84470476052c50f81f3025a147c53c852914ee136421385850cc6197c32a86730c8e199c200850908de29d426184a48c5329c40ac8b548b8f00cc2188b23072e019a2c2c427067613922bcca4902be287c0a58a70884b19cc2c241838306109416685788217042c5b443598cf6171c11040e181c201541ac45f59292057c524435981c2013453880e106b2299c4a485350a62)) (q (ReplayFast.packedGroup 6 0x24a089ca31147215fc4e840f7833e024a034c5d3060d018650e82a11441008e0488023054601844db82df00e2024415689bb07ca0aa44da82a3136e09ec0268069012a262c01382c90462013407b8337161a26b207bc38b07aa093a070c04b164a0c12034c0ed01fe01cc4d640618122018401182a3143a0ab451082a9143601c41f280e104f6013404a898f089a01a40138b0d025a114a070c04904f603b42a0807380520cdc1c586230c422c0458e80f7029901860118073012209ec02585f11682011c156828900e20244023827b009617c45a080e100ca018404a804b0be6053c2f8850b07ca0c14164811301e62c344c64113961a044a165c3e91501044e1f2830507160b2419b898c81c30aa404a8519132501ce048802305520a8c156827b00e229a452c806500c202544ca806905922c344ca802713ae173c19b80731606093a011c09100e2044c01180e1135e26f44dd89b7054e26d413d80950c0e262a147c42108c503860118113012209ec03884ad055e03845118a1d1436012422182650bde2c041478095131d038613d80e10ad609ec222804b0be22d0458e8649008e0254165808f00d2264c2108463096a14cc4ce456b809617c45a08047012a15ac0b082ca81c3011c5358a5901c202544ca44ad84f60a9c5108a69008e012c2f88b41051302542e64023822602441b882af004626bc4de89b7088a0b7c02680710066024413d83e504ca17c42f98b1d0a16053c3248305083a0b0c4df843704be0ccc1c5823181fa03cc4d98b4f1359008e048811306e20abc13d80710046288c50e8049088609942f885f3163a142c0a78649083a289421b803307ca0c14161825f06660e2c07e80f314320a244e740238122044c1b882af04f6011c118802314d6012c2f88b410597025428c899a804701c4048827b020600cc02680950046012c2f885f30a16053c1f28309060a12d425882c3161a0b2c1c5838501e60d744f1851d13c10b2e199825f086e10ec4ef83391519008e586899500d20dc42e480470b9e275c079802308a617d416182cb0c4229b41c584370666097a118c11301220dc4157827b00e208c45268a6b009617c42f9850b029e00cc1f280fd060a0e2c161833304be10dc04a8a830596266a118c09102260dc411882ae883b10742588462846301c4048827b07ca011c0b08a47009617c45a0850b06120c1425384ad09620b0c5288a4f086e11cc24c81910a322642089c09104f601c4150829b0226288c510809507ca08c22a0c0ff139d08c650d898f089a17a2089c09105360a8413d8071022626f44dd89b5012a262c14782c90bca142c2c1411381220a6c1508071008e08c40898a7d14ba02544cc828f0bc210942e64113812209ec03885410206044a2c1c3e50609044e0288b0d012a011c089809501c226342bfc3e501e6189a070c06901c20a3a2a0c091053609ec0388a5f020601445868095132627540118069008e0f94079811508a60b2c53085f50c021884184838b096a0ce4532854114c5114e18280730b061822118c04701220a6c150827b00e2114c2f6862904620254089c99b0592009c03486130bea0ccc19b857f13ba01cc0178113162d184e03482c90bea184a118c161012a0f94118462980ca0242118c991046217a2313c88b04cd184e2f0824e8c1b150451f460796a20a3a302cb1d009515ae52689910ad62912147c027051d17fe213814c8bfb00cc218825a888b11142258a6a8bf329f40ae8a3682e705cc5268a1902ba28ba2fac425011d17b652f8161148915ae013828f088615aa2f4c027051e177e18285d38a1617922e7c995022a275a2e6c5191331172e32484628b930f9453445c586a22bd2255c05109cd0386070808e88bb29ac50e815d14650246048800b009a03ac031809088a712ac525444d931e0b2450d4231948a0b244c8409181220134038823109ce019c5a180ed020603fc1a78a4b148e274c1f2828511fa0d7452a814b1432012c2f9814f0a2e0e2c19c8a5284632d0c1184401889a012a14ac45504f108c6048804d00e20a54118840100ce040c4d98a4b149a291c517804907ca110c25b8265089b2c941844401852a0d3c0388231084602440268067012a040c07f89911496274c08e811507ca20a214ac091009a01c413c845d08aa0fb42008a511366292c5268a1903560f9414a8888851f0b241474441886e096a217c3b305e50a1e2178a3684fb01d400d42318b8a29a41438a7c812301340338b4301da03fc048827d046110be1ae8a40846301c421782f7069e110422983e502e611342e48a17046223522e4c15913a228cc02585f10be6142c0a78309094e11b42188a31066e0e2a220c44108a728840ac8a3688830a145198159143910be2738173885e05840b98a1687db09a41f6442f947205645114091809a024413ec45d05ee075e22b80cc8123013404a806701fe2d0c100807101220bdc1a78423023a11042298431085a10bc17681ef06ae09f42e483e513b6266453f811503ae1ff22e4c82911f222b447d80b3131a0b244ea427d8b9229a413e8a5c8b930a341428a5888831104255ca2102c229f2220c3e50b8a20a4096816113ba04544cd412d939e04544c7409184c209e4273844108061154048812d02c22882096c0ed00e20f9414a812d094e0c24301860702c2) (ReplayFast.packedGroup 6 0x134605788e68887134451c844312e1134626d816302de285a233c46709a119d627a838689f7051c54844ed92e62a7c0aa8a4289b725140ab8954890713ec24a8544865b0cb428884ed09b511e624184788ce72bbc19b41f187620be2049c1f101250bc613582f08ccf199c4b441f38cfa0cda049c1f3034a024a338caa712d205ac516466f809a03aa336c33515a519ae1ee84528cd30ddc57d46438b5614340fcc1ad0a9a07e22e5c4450cd1140e28085030c86172a334c59705ed199e4a98157130d199628281fc8cc7085410487a68cc313d42fa465b8aca193a32bc227044a1f8a32ac48f0aca139a064c4f7019207ba329c46b0569194623d8188833312440cc464f891a0372325c26b05ed192612482d28c8f082438741f583ea06b21a6c0e30699191609c80c503dd16160a187f4854f1614153463f83d207ac01d813e8c7b1b9c3758418825b1d3c3a98418806f00dc09646358072097a00ac01501d5128606483568863128425184188753157431a43a387460ea20ebc3d90c79044e21881d6805300a40894231805608c22fec29316990a9e01482a687270f441c940478876011a039c03f00e515461eb8546874f0aa42fe433787ba0cda0facaef0aaa15441d381f506b118f61b98afa8c6b12740de83d489cf13d42a2430f892e0372151c30f05d5011e01e8046829f0ab41518431164218d42fe405788620a640a7805704ba139c31ac3cd057a2c2a319c04d014e03fc075426f84de0ac20c9c0370325104601d84108b0b2c1c2c241938872064c09f4631899210b424c462f89ea07b2208c18f08210a1e143854a8c5b0e5415a462b82521b4a314c5a70bb1116e203801a856700f459742418482090c15942518c9e116c1284627879e2c6221ac437086a0d4a309c56507ae151c2a484eb090111de23b83b4806b196401a85f88c1b039c074801a8c130f6c29e8111077a11c2240c48909021062303c3d907b623c2301c46704e20aba300c30f16a50d061928377068117fe1eb85488bf30f5c08f43c9844a06d41e445f587ae17ce2b285468be30f5c2b285488bdb0f5c06043a987520b1419f45e983660f260be8188810b021432c418b837e062a18bc3c9062d174e0d9818a8b9f09d459b41db826a076a2e6c1b702fa11f403781888b930c041ea4411887204fa205c40b082117160be828e8b072cc42ab457f89ea07a21e5c3cb083915de10d81f6831708a40e48205026a076c25b818a8ad710e409e43a585aa0e941f5443d827a10f421c854a8a8312dc0f0451989e6151a284c17d036e062225cc2bd05c912b611284ad0bae08da25bc5810b4912b630e85b3095912d60368658896302ac19f4277894609dc17b44ad831208740ef44ab89ea151a245c2c100d5120e245848308310c5e2b4831688c70bb41b1445d826611ec0cd444d80fe113222bc20f038608da229c49d0aa9113603b801a889719e40fd444983f62cc42a9444588ae0522221c155153110fe04186588857050c0fc44218106046a20ec31907e1100624e83d487eb0c641e483f087df123c2a443d58cae15521e2c1c9028611242d781ac869f14f428281c9069d0eb603681168727033c08f435185da155a1a7c5d10aad0cde2828552861308a41df806f060f02cc08b430587260f141f742ed8c361a0a174c08302410b7e1a9803d088100c62198031027d0ab615184aa854f0cec2ff428f86b216840c4425980720962144c43f007e097a129c431054a094a143c03d0b89094e01c825284cf0b542c8850884cb10c40a7424f83c60502118c42b04a1075e26782a508d9067e3028576829f0a6412d414d8c1e0eb2096c433027d044e19b814c81ef10fc0a040938ba21542048c2ab099e11b2039c43f027d018617483b105d9013e2d38448808f0d4412f40238046013c0eb82f70046013c5824023808e26bc048802300e626ec4d882ad00c101ce038809104f6011c4d78023136201cc4db809307ca1002049c4b7097226f44e0853102b226ca039c9b1054601860ae89bc809313dc1a94047808e012403886290046024413d8061142e01cc51182ad0552288450d83e501ee0c2430186011602109458e826507ea01345108049011e000c0a68337012503de0388a2107ca098425c8a2d0a62146c50c8a2b01fa0d741a787ca80e7012413d8443096e09942f88b1d0a16192418483e514420a9c1478a1a80c301c40118047009218a4048827b009617c45a08061055a0aa407b8a3714620f94024804d161a2744079807280c3024413d8047009617c45a0804901ee024413d804700e2008c3148061146e0a9c5188a390842012c58e86490bde2c042258463083a12d451d8a43022627440268b0c822700a40a6833b0c1901860118a39012209ec0238071009617cc0a785f10a1609841b883e502c20abc0708309145e00cc16184b1096a28ec521843704be0ccc1c2851d050d011e3148023012209ec0388047142e287403083e50546014414d8a23143612dc18486031602099c049cb0d139d011e04880230c52044c15682a31466067c03885c9009a0a8c1548a59055a29a413d804701e6024a023c04701272c344eb4047808e024a089c0230122044c2fc82a108b9044e011845d00e2008c048827b0c52013414d8b0d07ca011c089819f02ba297c4ee80f301270cdc1c58621084a))) (q (q (ReplayFast.packedGroup 6 0x2ac214cc07112ba25b214bc16702a205a44b0428d943228bc0ad8946850b2a440ab8ac6812f0a1404b428b94862a2c0ae8a2c850b0c6c209840d0949096e09a802284a713dc1cb84a08307021421f818284a31544042854b0aca1262127c461097909362a884cb0a95067e2478544830712642ff4181842e057e055814f89ea07aa089c31105c903de23584d480870f6c02140e1961e0faa053c2831419025e121824505e502462c6860f067d015e2018409093101360dd8400809713645a58b2b09c900ee01d824e808b144c1b740438abe154a01bc2bd161100c6026802f0bc500ae338815f02a6254a013c6470e4900860a98a9e803f10b4290844f0a3e146c56c8021003e09ec236802704b600ac4bd814f15aa0a1418f8ad68057113c14b828b15ae2b5408980571596056c553402784f62b64019897b05160db456a401f8042148428b851b15be147c56c842d089e007c4bd82a9004e01341d382c3055200cc2368067094e0c7c0768ad707ca0e2c185850b0c49009e199833904ba00f4504401f8042148428d801f15aa0a641b6401f8042148428b851b15be147c56c842d02962a9c00f83330672282401e825f04ba0b0c1528ad715b20f94070401f8a3614840a58aa7003e1814310401f8a3614840a58aa70042148428d851f15b2067c02280fb07160f9456b82531356007c02e40218a3614840108acb004e25ec0ad80968053063401b40218a3614840158ad30a3e2b6428b8adf004e25ec2fe85eb0afa178458e8021051a10b401482b1048601540a58aa7008601740aa80f514ae2824097803b014e04fc00d818d091500a61b6802915a900ae216844f099e11b428d852115a6147c56c851715be009c146829d15aa25ec2fe85e1163a00a60a5804b154d009e146851b0a2e148428f8ad90cda2b4c56f842d089e009c565802901222b5a014c42700620d6c0a58aa701ee17bc580824d168e00a4163802b14122b6c2088a5681ef0ab40258ad4806300c41f283848063109c3118b01049a2d1c16382c900562b6c4d5819314ad009e290851b0a3e2b640138ad707ca146c28b85210a3e2b643368adf15a6109c146802715ae00c44d582c90bbe0932018c51b0a4200b40188adb0326060452b40318a3614840138ad7051a145c56f8ad3084e147c56c866d09660b1c12685e50bce19342b6803108fe0ffc27281cb030603dc52b41838a3614840c0c151012f052c553403182fe06040188a56804f0a3429085170a362b7c5698427085a113c155846d098e130456d8add004e025c4d54027859a009c1288182851b148428d8ad30a3e2b64216844f04f60a3456b831b08d925ce146828515c509fe572827f15cd10b621685170a361512336c66d15bd258e4b988b485970b2c03843b387660ec41a943e387c601c24a7c9c1129e25e40a98962938327040b5815f14492706527815515491ff600887fc937f072421949bd89ea152a4ddc1c1046d26e610182368ad715ac4dbc13500e126d6246888b8aca222a234c39508d20aba249c49309f2152a2e8c53d02fa174422949b3936623441bf87ac93670e0c1be87b08c6b0dac31a445b857a0b92120c24108b60ada4d8c39d072209e2064c2170191003e0078009011925b64b68155152918d602a827885c70b8c31a49af87660ec41aa495d82a2059c4ae49ad825e065a4cec3d70a95266e1ce82b486630eec1dc88da83df106c12b8331087607ba4ccc9990f620dec472499986fe0dcc3d9482d877a0eec1dc882c85cb0f4c17249778912123412f494b92ee257c0a8894a92ef059c0ad8a208103020400d445b88b6097a33bc43704ad18d621b863482ef25dc0b0899902ae05bc33b416192ee05dc0b086769333251c0b18a1892ef26644bb815302d619da4bbcaa302aa25da4ccca4d1446057c4a6497f92fe26640ab816f12bd26664a58163144125fe53e897f02aa2aca1afc3d906bd00560078014932f0f4417445a38a12168c229488b879e222a4cac1b302fa06b22b5c0730ad62cec03040b9872e02e408749938392111a4c6c25b06ad02fe04480bf0235262e24a84f10a89078609a81e08bbb14142ab8b3108550c1e11583c1060d073e2ee8336839b04440e681cf022d261e26e854291f702b447d4973826a21b24b8c22303bd2526071801a868302c41a0444782fa08a42234945840e077a47ec20703f507760e481dc8b07155c2828b3283ff160c0ff455787ba155a47dc0b1107114661e7851891f313cc37548c587a6124c2788542915b0c9419f488b89e6150a0e7c1d3039e013c0c241cd84520732274c581044107460e88184869f12741ee834e839b16242c783590b4e08740e681848867141459983368283072446640f78866050201fc03f01ed138e271889b041e22fa271c2050412229a1fbc4e907ee138a444c225030d1ff600480d48f9707ac01d81e8887310e42a244fd89fa0f3c2a547bb866e1f2a3ccc39d056d198e33188bf041a1ed2329c39d0ca5155e28285568ea70f3412a835285470f4c24682a283cb07942a8463f8c7e0bda386c2ed06bd0cbe19783b48c7f0154075443983d210e431f45ab8b320b520fac5ab03e91c2e0be81848dd70e34578453b873a11ac29d4231858e08c233dc3cd05c905b60b68a988cf30c4c329467792ae250c0b6896083cb07942fc44db9046) (ReplayFast.packedGroup 6 0x255a0d2c41b034904b61eb843f04a1036e0e980db08261c9206dc559082a103c203841701b6074c1fa812c81b715842ae84390ea9029e06d80a6830710542038182887315641fa43ed840607244b843c7891e26b21ccc71d06fa1c5a0e9c39903a61ca21ccc5610ab61cb2126c3d704990c1618286fb04121be2078c26b078d026639486f1093a1cb2013c415081e16ec09780270336020c04a8099026204bc58980f102ee149c134854a81e304bc29885250a5e07a4078404d8d6e1b5c24e86da804f064423d8415081e16ec2ac81b1087e01341c482fb06320e641f680270db6049c3aa43ed8dae049c3a74027893a0ea425d83db0cba1b4c0138575044e08da1ccc6b7024e1bca1c4c40f0026006404f82f7064203ac03282788643003400980e504d6019a026c1310d861bc439487070e5a12740a189a3022a27bc026809f05ee00c41358632809b0bec18c804d07b61c9218ec1c501410b6e12e84b885970c641f642b18d76049c38042a582a61a2409386a884a310542038250834706ac0d18a9485170f6c2aa42838a7a05f424e81f483a7157c3ac411d87ae04720d2c415081e129400c800d01a604bc0d286f90dde1c4c38a849d03a5090612086df0de2070437b424184821b840de86ec848306d40db8728804304c40978a4300422b2a0e9ca3d13f2074c56441d987120c22084c00d00260c8c03340f9801a006408480d281e3003400c80db01f2043c07886a2834f04c409789d1139e05744ee416f826204bc145416b92d6055454840fd820a029e07c80a701fa043c29481a681fb104c07e8689034e14a407840fd826204bc0bb852901e205bc35440a781f20764209852d0a560864098812f014e25fc1cc86d2814f02cc05340f9882603e407e81d902d6029c0eac6a90d1205be093869a814f029c0b7837301ca07520b7c131025e05bc4998935127a055c18e416f826204bc0b789cf13b6058c21c416f82aa05bc22741d58e42049c36740a7801a004c00c8417002e1c3c39281c9014e0e7407282470e8e075418a809f05620b6c12041d5840210542078407082e11ac09687550aba10ca053c40f080e0034009825d0e62041c07282790e8e0dd450580a7127905ae2078407001a004c097816b0d52043c4d8839d04ba1cc419087250e1e080c4fe828313fd05ae0b581270d36043c1c88131025e1c843838177025e147c396850513c2281c0ea8a1482d71a240878391054903f607c841301fa05ac087839103b202cc36982a58d9e1b0c35f86db040607242af843283b3104c0ec416b81f203f4209816b03b31aec38081270df505ae2038131001a04bc05986d3073205ac0ec833b020e25fc52e853104ba0a9416541d9826204bc53f8951145214d40b18a8682d707640b5439986e60394367416b82d605bc0aa8abb0a6a2ad20b5c98112ca14d40ab898481fb03f434a40f9873203e20a9c1530252049436141538da6048c39240f98826101c006812f02d603e44a0893302ae054c49f89370a6a14c449e837f066a1c0449c813504be0c3c37340f981f211220b5c131025e273c49a816f02d603ec4f6844d13cd113e4f6844d8a6a27aa224c0fb02aa058c4e989db087314d44ee40fd81661a22078c0f101e603ec07e893681e310e44ba80f1127910e607c80ef140510c64f589f1066a27a220dc40f080e04c40978165145e2a44236815500ca25aa20cc5050821104e2b383f4873302bc05886ba864324ec49c8933050224fc29a8529126e07544a0431d8a6a24fa182c205041e1c1a0d2c413034a1aec34a81230df5069618e8431034a106400c800d0826034c09886c302521b4c18286b70d9602c420d431d8862069420c8019001a104c0698407015a04940918725063a0c1412f87190e3a27f4124871707320c82218c1a508320064006841301a610c40918439015a105420781250e4a15a439486f1094a1274502443982461cb2218c5670c561b0a216c36f09fe11220d3c131025e05da0d2c69b0d1208ac08881c9083210b4358853d0d2210c42ea850d06b207dc20a840f034a06740d389c90b762732218c559046e049c0de86a90ad21ab2216c6910d12106400c800d0826034c21680b30a321a8a216c1310837050c4f344198826081434a820b0df5104e0068019025e07a40f384f701a910460e488fc881b0154211440984a6106c06443cb86220baa03ec65907962334460871302521ea403e80750699100e0da82368797159c1e54349826a150201bc3d3092600dc19482bd05ea2cdc201838b0692152a201c2bd05ea2cdc1c5867a87ff11ec58942b386aa0acc1a9432186420fca1f8c6e5026a1bf21e3c42f16790e9e27a8438871711cc22a808086a30f741a88366870b0c941ec8360863b0f1c18e83f0807300e4171825f0876152a04bc09708f102e604b80b886db025c4a4434d812e0d3219cc09708610c2e04b860c8607025c30942e5812e1202063c097018d0b6604b844c8593025c16c4081812e106200dc097003501e604b8079010109f604b807d04f90ade4cc88e711da0ddc3da42b1862a0ada156c7e308fa210a155c22308ad091625885f88487183c2fd4097812e090c12282f885530c0c0708452850b0f6c229417386360bda0b6c66702aa05bc55e416582e605b40b2816902a22a8a0b6c28502a605b214ec97d02aa)) (q (ReplayFast.packedGroup 6 0x34009801700320084033802700561c7401885f901f900c60108023078e005c20987250032004c034800d00ce00ac1cc840704ba1c7437080270df604d438b8131025e28dc5108a5d02b2092452580f90e3100ae203800d09e626d41cb898c8043006401183c7002e1b84034806508d6029c34d86fb026a069c05880ad0e3a0184361401980d2003400c802100ca029c069806101b100860188068802f104c0348023078e105420784070262004c20b812f014a0264010816508d6005c0858233145e2b141f3802b026a18f200bc023026204bc04c816508d60f1c1d38413014a008406d8017041e1c042af870481b7003420383d3136a123418f82da802f008c4f9812f145e003400b85f901b6023408a89a8813301a4081809881f30f4c246831f09aa14ac2a1409980460294034800d0026019c053846b013203e2052c1bf02a50266009800d00ce11ac0848413014a026435440a587d2029204cc4130202018404c41018e02003400c80d90e7e02c408640a7801a00640978661020102960118131025e2b340388157152901a60348023078e104c05280a70d36054409681b30de1054601183a702d6084c37d40a780460f1c0348413014a04c409781bf0886029c01183a702d608541078694825b04bc0988023088601a420980a78a5617d404c40a5804604c409786e10dce054c3468443042a11ac0b586e30a6a016c1c1896e80d3104c0978131004601a422183c7004e054405284c71116029a052c02302a204b40524151825e04c40118069088613b42a885ff0a56131c0b5829907d208cc392412d801a04bc098802300d2110c235840702a209741e38017011a0f4c246831f097101a62098153037e01a401183c7026204bc39280270df604d40aa815902b605740b3812d12990556098812f128605c40ba8167144604b629a846b0732252a034c023078e189c0968aeb02a626d4098812f037e1bec0348135125e056c4c7415180460f1c0068017136a0184046412d80460f1c006801715d626d4046410d804604c409789d113ca055c4fb410580460132080c62701aa18ba053c0a70e3a1b2c093873e81b71aec09a86b4805704b43804027842e0e9a011c105001a00ac0138977004602562ac8518805700ac08280230ab2193a015c105004e101c006888b04bd009e082831b004e116c0118559004e04142ff81c5001a005c0468100804f008c013831b01b5009e01381c50209009e013802b0129041606d802280572d4c25f802a812b0254036847b0046156420a84070262003400c812f002e1264318808d062e05840bb85f9049a0794055810d09ba25fc1f387250dce1bcc38083c9045e0d22013c415080e009c24c81018cb20c5c011855905620262015c311082a103c0a8402787a60b9a011c0230056009c0e3402b826204bc0808155020a02540c88163005614ac2a241558046103c2038131025e026c18a846d02c505462528b52820b008c20a840f094a0e22015c02b154e295c0aa897a8203008c0e340698dc21b0c037871880470c6c2078131025e008c03484c5098610741f9816308460a8431a40698026006417b815105960dac07540238aca0c6c0e2840f0262003420b812f002e06ac07285150046027c0b68163098609a417b860104ca0a7c04680690202047a011c40f002604bc081810501fe019401181e704f20c141f88ad515c20d7456c41ab8636004c00c809901d606ac04a8321084604820d5c31b026204bc0b184c305ee0dac146807103562a02146c131053a06ac55b8155130506ae1f286a90de603ec0d54069825e04c40b184c3054a253c0158a5715a62b5c56c828d052601a2158c0e506360714207800d0026005c327808d013e0e2403284bf04f2108c2a442a5826204bc55f8a8f02aa26220b6c131025e132c264816382da199c5168163151506ae098812f0cce25a449884c303562622146c131025e05dc266897a82d704c4097828d02ce05aa063c2c9018d0a5e193838d04e60112063c3d1018e1baa118c3d30a9501a61638231095201a2142c3cf09e617ca030c4f30be9002e005800901d500fe01f806084a702ac08b4251842e053a0b3c1b102cd09061b9838483eb081c4df4169838a05a20eac55b0509074e1e788f8839b0f4c24941a580fa205a0ccc22d0399024e0d58092830714f40fa40978672025a0b0c20102c105be15e831105e90326064807304a5054e0d88153078e01320b4c0870331054e37081b90dbd054620780130596039418c839b04f20bda096c12f0afd0136026818308260264207840701b603e428c846d030604c4097806509da04b405384f5042e07a2053c00d0032029a096c71d03861d0a07cc13102de03e454f8157159d03e60a881691579013620a8407025a01341eb843f010a1264293854a809b04b4298804d01f204c40978103088503e62098098809b04b40268413042e026615281530d3501360968415081e04bc20985330a4e14c42528241043206544d6804d02a2057454280990342070c37b404d882a103c2528131034a05a414b8ab900ca03e404c804d05c20d5c4f682b1038602cc3a141a5882a103c2528131025e289c5118099095e06e437b412d826204bc0b28525082607a4096840f080e04bc098816508da054c18281a502ce01940ea4167826204bc146815102ce) (q (ReplayFast.packedGroup 6 0x16bc2ba81ad018e024c38840c18826001c39c805d00ea00143ab853d022208fc11e849f0d06155424d86f508a618043a8400780ea104c00287570a7a044411f823d0786141c2c485f70c16030400387508183104c0028075047a08fc3ab853d02220f0c02e849f0d06155424e86f4800f00141e18413047208f42b2800680bb01d420987270eae14f40028111047208fc11e85590aba1d4402e87390786141c2c485f70c16001e003870309ce195423d86e900de0b5a003c0050786104c06086e907de067c1e784dd000e1d02060c0050786104c11c823d00de0c2416b8741013311ec445405d88261d5c393855d0ea2156403a853d000a044411f823d136a0f4c24687410956150c1e0870309ba141c02e407588261d5c1ee80e50e9101763058006808f12542a54007800a08e411f80b30689001620980050daa196420980050e4e104c0028007008e1aac20980050e82030c1bb874902d61b52023c413000a1b54023811901821c0c38881c902da02ac03680070eae0174209871101ca10cc3a4405d882600143a086d5047208fc11e85590aba15442ff875109ba11ec246873902620b5c1218344800f104c00286d501860dc43ab800d0e92001c3558047019e03e2023c413000a17e436a4007800a104c57586d4800b030c1f380470dba011c00286d9047e08ec04c86d102ae1ae424e8350800b011c03a80c3000a1b1c1bc80e50da100162b2846b01860c4c06d80dd04f6129c03a80ed07ca001c00283fd07f225f402e8ae881bb030c11c829b0aca0f9457240db818601d41b880650cf10266072807480bb040402e4075808e1b74023868b008e01d41ed853d01860dfc366837b0da20c9c1c186c706e208fc11e826b062a2cf427f86c101ba19f433f85bf08221af427b810d077611c410f8159041610b203ac0470abe1b12023c09900ea030c0aa80db0abe0f6c29e8239047e08f432c843f010a01b408e803902521a8434786a5008e0df42b2869f0d5e11f41808267062a248a06dc71f06fe1a7204cc07501861d141bf83730d6603943a640818102196203ac0c300ea0dc457586b306f600343a640758666030c03a812d07b601d404c8371001a2c4c23d8aeb0d4e0de434f80db0d420c041d4869281b709540e6830d01b609b4234409980c22bac357407587a20dec094803500ea1c8a006cb1307a20c9c0068297161610d42888098820315ec23740dd8aa6155427f849b021d01d603a8120818703740ba81a70d4e05c4061815d0202021439b410187b608e411e83bb02021d2c2ad830102ca0fac0bb873c82030b0c1ed853d0472018433085650e7a00e437f80b10202249c2af8722808f196403685f9047208fc11e85510bfe011c23d89270299069e0b5815c82ef18e428783ff059d05d60aa815c82e3057406e841302d61d220b6c41304061c420b5c3d702cf04840b0c03500eb01d401140c382ba037406180850e75030e397816108261d5c3ad874d060205943a2832709e60e3406181290d6505961dd8239047a059c11c823f0bf6183c12241618586104c11c823f047a17c403085f5004211ec01c813109ba1d1419e86110b220b3c3ab82fb05fa1d34399838f0c05057636280dd0da2104c36a812901ca1a2a06ec0dd0d8a037420986d50dba157c36083dd047e08ec282870d066d053628385f705ad03760aa80dc8263104c08e8741077e1ce208ec3b907761cd2080c239047e08f41dc814c81bb037420986ab047e08ec080835f0ade19fc35980430d39040635985050d2d037606e8161047608fc1ec83610c32143c11c823d02521964036810107760b44180817105ad037606e84130daa1d043ab8413072603e6381871107ba141408a82070392112a06ec41302ba059436a80f90666104c11c83d70072047c32c80ab05c60374118855909ba03f43058aef066e1c4201cc3d70072047401e804704be10dc4ce40f98826059436a815d06660d6c098816d02d603e20b6c413047208ec4928921122e0a841cf41318826059436a815d026205ae1df80850e7104c61ee8239047e08ec077813106c10596094810102da0ee40ae83dd047208f40b5806d02ca0b5a07cc3dd0a7a03e20b6c15d02da0c0409486c502e311ec2f8872a82db0ee41ee8239047a05ac036816505a105ae09486590d89059e25a82d082cb08fc11d85f70c2e0d820b0c1290d890576209875702521cba0adc14303f9056608886c481f308fc11d80f882af1b4428286c0829b053419f4155806a17e432c8075016a01320a9c1830b410546036809e81f303e430c8360826318641b4833e825f0b0415782b50066008a096c69d0e3e2bac3624115847e08ec2828366821f09ac5ae82f0821b1b243a986cc821302ac087410580ca027a080c71b010a1b1207ec34307420d1a006c29707a20e34193836f04ea2c2c15f82c1001903e611e823f08e1036e1e684f307660d4c33d8329090a005a069c0b50101031e11289ba817311ec2ac85fe814f123c269404b884e012a052c03d12b1026623a8016801b00340634037801a00da04bc00d07150206006827c80f3003403c4069801a025a033c00d01710136006836c806300341a6402b801a0ce2011c00d061500860068302803700341724019801a0b6200bc00d0101004e00d800d804600342b2804c801b04140348023078e) (ReplayFast.packedGroup 6 0x70c3c440c380fa08f408e807d001a0f6c10a8129024a237445c881d06f607d406185f911420c9406788da842b157c090411d8472085408e823a847308ec10a83e10471030e0618336847701f411e823b0ab2085403e800d0abe0f5c2a388dd09ba12ac03088a111b60d0445c84190b6a185211dc07d047608f609488e28477085411cc661001a01f409488dd117207d44504215825201f4092881c80fb04a403e8559042a0f5c2558519045f17e401a8b34842b01f410a855b0475085610a81251049087e2828668842b0854109c0350425085603e8559001a181c10f82150956189c0928827103e202c28286690ade19fc2ab849b03a1085610f800d00fa181c2ac8125104e1fec40585050832170c30d86690a32207a08dc50503ad020e04181c5045e046a106c5330a6225fa03ec12900f902ee05d863e82db083408c40c38a0a118a03ec3bb001a085411c807d0c0e23c447b837b06020fac31c863b0a1e15c4443843f10c211f40b6849b0cb217e40368b0d01860b5203ec239042a0eec00683db00fa0c0411e837b07d618dc57781d5066e21da11ec88106020f6c1dd83df03aa127434086830ae2167c0b683eb10b6265c15b407d80fa23bc19b850503ea19fc454856f072619a44744239847208ee09288268473087c1bd83d9042a0eec092882506020fac31b8aef066e202a10fc00d024a208210ac00d042a087a117c6330139087e0068607024a209c092882106f60eec18d880b066e14140fa867f0d061fec2b7859f06ca075c1f58261103e0bf417984f703d611ac1ca862d0c6626ba10ac00b042715943308519166a17e2107c20f0ac2156c3dc420f8faa157c3db41fd83fa21842b0887083fb157c2ad885e8143156c461402d8142028c016808c834f0c040d385a90a1107960a18994834f0eec2cf85990749068e1ed80e10a9d043618d802b09a5029e0cf898b021a029a0d0c53d13250476030811c82eb068c4e581a1138d05861c78160801b07940068129024e05ac3b4400d8586003204bc40b012d059e11581748037159400d412f92e609fa024c48f0a9500360f2804905f60bf418081270252059c2b2812f001a1d9a0b3c7bf0ee2069c0b340cb8aca032a0f2c1e50f5e04940fe41e583ca012417d82fd02d604bc0f5c7ad024a206a097c26b071e11ac09782f283cb01240f2812503d607f60b5881c83d70c040b5882483cb1ebc18087b683a70ef41dd87ee814f159405341d1863609a20d9c3bb07721f020bbc1b50f0105c60be81cc82db11f40d940f7864603da078c47d075101260b580490252049c3b9855f07b603a4073875f0ed20eec3b1816d0ec2080c11181710baa03c4577876b08a60a143b84171835608dc3ae81b1037a0064050831b0ee105b63af87630ed20eec3b9817102da07420b8c1d3079e0e3428c8b1302e203442b28177088107462af83db0ed603c40d581d10eba16fc32a867f08a61dc2078c3db0baa176c577859f0aa6114c1f58b1509fe1dc41b88767063603c20ecc3a90ee107460b681ab0eba19543b881bd046e050c2bb41ab844a100a0b6c201040605b43b0400d801a0f5c2fc803509562cd2024c16b009206ac0928827103a0eec1ed87eb03a220940ea86830b3e0fac1b8838302ee206a0e8c31b0aca032c28c87fb01ae207c0588a12835705ac2ac8125104e202c2ad88250a320c6c40f80cb0ff6035c10380b1043228020a6c49b02630ae417a40cd80320c72024c7af0f121e8c3dc814d07b60eec06685650f6e0754341859f07d60dc40bb89b303a60c9c1e7813101a206ac02440cd81d21ee41ed87890a3203343db81d50d06167c1f58371136605de18a816182ee144c07840cd8f461e2418d80cd02862ac20a6c53d0ab2156c3db816b0a320c6c0a687650f621de40be81cd0f2e032e273832d09561224015826881130584065808900450736116811103920762065c0cb023506ce0db84ba824323842ad88e28113022409040cd8b2e033425182f6812f101404b4131864e003409840338066097a0bbc26b0c96069c2178176835f256c14089608357110414341a784d6108a022c3af008905de23b84a480f7004c03d806a82eb0724056894482e30c9c1c6804882db13d40f587cb162d05961c6832d064e13f40ae801704e201120aec38d064e0f3c27981d316260e1c16f4159877a0ee440f4157891e222a0a6c98b033e13ac034802b0a261194139805308bd04c627983cf0565011e2788046825b04b43d582030f4104b61058211113902261d8806a80f701ec044411d87720472006c38d001904761dd89028233050c0fb411585fa2c52087c1d50602038206cc01100120362086c4eb0055040630e822302fa074422340898112004a07cc0f911de156c47840a98152091a00bc495090e005a07cc5610abe244a027c1850392013a06ec813040a200a06dc7f30286204a002c0050a05030e15c805505f1030611281e0812701bc1e440758aca24b2003c30f04ae19dc21d8544800b00140038125024e08fc11e869d0e5e0f6c304861901ca1c8c08a870880370e4419684e709ea085c00d85130a7101762898511002d001e00284130e4e001c09186aa800f104c37a8413000e1ce400280c107821d044da87510e4e13cc1c386e90382017403a82270eae14f40888453093a05f43408685035e))))) (q (q (q (ReplayFast.packedGroup 6 0x24e03980390126034c0808853109e159410b84f50036146429d886910ce218c0f785050492082442981430261040603980390126040411383c3036a05f403785650296085c273847b031216a42b98253029d052e069810102960f0c08880e51166138c29e83dd0a0a159418d851902b622c42de85c1064a16bc238814d03c9052e44d8565004d040608080d3004220142b2821709ea006c0a185190a7620f441c882903de1414124820902632b440a58aa0820320542f6889a81a721bc45b85ed108a01bc2b2821709ea139c255801b0a3214ec23d890d12020f2412485a90b320b4c17d800e812701cc01c809300421f8c1e1886f00421f8c2b280d30a32219a069c8530222080c0e4804f0a7a0f7428283250bba10ac24d85bd08e20c6c0984099839214f41e282210a9a16fc2154093844601cc01c81b502fa034c1e1806f013214f404981990bae06ac2ac81010392050c0a9410180de04d40c285a90ae60c2428c88c8813301bc088817d036a088c01c84a7119e072410181010ac61a1c5948151039a0a3c04c890c82a301bc0be853f028604d40c285a50b5215e42c0857302f60774184841f09bd04060be81b5044606ac2eb861d0201034e0be81b5044605440698559020620540e482030286190c2d085b1026a07740c384dd08f615120a9c17d036a16b42de81f88207088c0e583d7023e19642fa80ab00da137427180b903c1034e0da822301a62054101810281a7072c1eb811f0cb217c42fa80ab00da11ec26e84e30959008618d83d7023e1964010827701a505461118845119e0f5c08f8659040602ac03680b907da13742fa40b982fa06d42db85b30b4e175c0c480b90355040609a8184812706d411381110b16040408b40398072237c4838073012610fc4468831037a089c484855d118e039448281418412073a049c9071212157443281c1044a22340be849d118e060c2ea8209046501ee071807a809f03944344039807201cc02788f3110612740dd88bf028216bc34085570125050645f8143028206b410e80e511da14140ff414187ba024e07288ec809f00e4039804f0126050421f8843044e22540dc81510ab2146448588cd01ca0514487807f07ba1414192810502b623fc2e183750c360d8a0a8c0e5119a073c4874093809e024c10084e3029313d4322814581be038c01880190915024e0e1855d087e051411382370baa2bbc04981cf049a0466286849d023105163fa849d102a051410d85dd048905162ae8103839e0912049c8790cd60952027c093038e040c421804f02830824466404f90da01bc1e18111112a05f40df82250a7a23340a181410ab2013c10b84e71522015c0a4404f90da22d44b1804e8283044411281ab02a6175c10b81a11169040e436889502fa071c0df82250a7a19642f6806d167622d44b1891f030a16840a083588127071c0aa86570aba03940818093112621e41048151066d024e1e180e50aba095c049814510d20804335815195da08ca081c0e3028e070c3fa881502a2050c10481031521054e08880e5121e0cdc33e858b0342045c0af88b4828b1574072886901c619ac282867d0cfe162c2df8145109e053c05b80ab075a122a049c49d037a157404941518aba195c15687e3048a0f7407885a305f60542049c17d02a6024a12bc55d10a611f403785a307ba095607288ca849b0394449409388fa024a122c0e5107908fe2ea8232813b037c0718019013900e601c88f4846b189c4734233818e08dc0de884a8073245401c8073046603944884233912e233c21f8845044e037c0718019020a240417f81470412050c23082330ab21464003890d04920dd45568aab0a6a2a82119c1bd046e17642c3857102f6117425e419388120e5c10b805f80ca2bda01cc91500e600e41e18227112e21bc037847d119e0f242d4861d0ae6175c08b80ab00be031c2ac8519121a02cc12888b680bf0804101814f116d00e6422889710de19642fc8aeb007211f403680d3121a0f2402f85a90b32064c4808315073a09ba0c9c2ff0c9102de05b80c50025041618a810482ef2174037882280a3103413482950845003e1348423052a003c028809e818303042844073882601ca09fc13f02ee1eda09fc1bd036e1de2060c629035501ce11f87c300e6123c3da81c5087e1dbc2b283ef079e1f1c06082350caa03dc3ce80d70f7a001c059824913e9030621f87910f6a06e41f783cf0f8e1dbc0e286550f3a035c05989fa80e71ed412282350466156411f80730f8500b600a802c80e71dfc112879102fa03043b783c300de1e9c3e9853d049a1e7431384f509ce1f1c23d8489079216a42b98117015607b409f8073032600240a1814713420cec4d2424d80de04440e481cd051e02643e340c18efe19642fc85ff0aa2198403680ab08f6030425b83c881831e7426e80c10efd091611f877f0fa6159418d87910f6a1e9c33185cb028606ac55385d504322bbc06587ba847f08fc3da87d10f221f4c21f876f044e1ed433187a7048712742ae81bd046e175428681198306087408c423f8f6a1dfc11287d103821f0c3c8817d047e1f4c2ae849d03061e9a11fc7b5044a1f4423e85a10a1201b403786590edd08f63c385050f1d08ee3b185050ed9020e04480828473080c3b142158512066a08ec7650f6202cc3cb40cf8376) (ReplayFast.packedGroup 6 0x7c200ec00f007203b400c843f09ea00244de801d005e0634331855901ee03a4144803d01fa14cc09983b10286195401a806b004603bc02c81790b36161c577850d0c2e17640b6821b046e23d406388ec81df03b407782b701e610c4091883881df257c07789ea81fb053c00c403d851203b433180f701d2050c06a81e30022051c5528aa1133e0b340af402f962e07b200ec0190012003c03f813903350026007801909ea063c0f6800f007210fc0768b17003213d4007818f007210fc07b80e903d214740a181cb02fe002400e802f007a051c10680fb12b2259c4b2894309b20cd409540f782b6220a074c177117d039e421855d108900d601a81c30372225201ac883037623ca00cc039001e04c445388df117e081c0e48019091e071401a8823045602b4445856511ce067c07b84dd11aa077c12483810b72167407e40198262220c46f8035007222fc47a88a7040e0724479849d0b0623b441180ad01da003c0ab80e901ce057446a801901ae239c1248161043227f20b0c6770429055e18a8160826304c401c803502cd04c601c80ed001e0844098848f038a10fc2b281570a8a03dc06b88fb000e048c0c34131806a00e4108822301da048c0c181311086090c3fa4119823217520c4c8950aba225a0c3c831107220a41c08249141614b44fe41318072003c21f813082b7048c3fa4039801e00e4049c1c5091e024a0a6c3cf09de012201cc00f01a600e2080c1c50139034e043849702b500d621f800f806a196c007403180c600c2007c10101a6003c01a885d0cc20532069c101006a003c33080d302bf057c46f40d3820200d42b2851901a6061c09188e6830f01bc11680350aca003c25583b709ce11ec05781170b1e169c09185e91105047e1ee821e81a7034c080811f006a159400785190cc2208c41c8187107a032e18d80ca830f082c1ee85050cd2187c2da85850cc9047e0768035001e1984081c183117d040601a8565001e12ac27a80730036014610b853b06360142069c035001e19844228187024623d2007c0350aca193c08f80d310ba03b4007886481a700d4069865b023e229c076800f115d034e01a85650a3200d42b2864f01a6239c46f88bf11ea040c29e8823039a05f444140d3823e03b400788c701a620c408881890202080c114817d036a06842eb8099046d040e08f88bf03160402069c11f006a040c069418b806a17c42fc865908f602ac03685d28313047c076818791ea003c484416b865e01e2080c03511060404446411f82d6047c42e814d0efd047e0b5811f114e1e740b3c1231009047e0b58035030e1ed445f8823023e0a14473411f8aca04440e4822911ea14f4441817d06b207342d888df023e059a0c3c16b006a060c2b28187024614643fa818711f6035c2b28203045205f40da88450432282448c8098830f15940e4822900e61dbc1e9848d136a04442a187c70f2213743e980b302fa0fb429e84e883071e9c0bbc123102905ae1098034823f0f4c2468986806b047c01a88f282270af4089415b87a60f2a084c109022d047e08f80ed02b600e208fc035110605ac45388bf11ea1ed442e818711da0224073817711be0f4c08f417790ba208c116849d02fa06dc0bb817b078616842d481830ae6156408b862709a1061e47a8883093a0f7428285570cfa19fc30e856f0cd2239c27e8393012e208c0bd88de82d700d445f81c90f6a081c42e822911ea220c24e858311da05ac46f814b87a6052a0b5c85d02fa06dc29e847d02d62174411817702220a3a0bdc22d0b99054e0db85c4821b225c0a188ce818f0f7428283370cd2156411a404f87a6061201ac04f006a241c042884302b6048c3e8404f806a054c43283d3018e1f8c32b884b021a214c0278185109d013e437855d0406073c02781230efd054e0a980c70cae048c422881502f61574105823e830b26f404bc31116a6025c59b417b838221143fa88150aba0a0a0afc1231061054e01c83d3018e195c0a9815b87a60af418880e516a60ed406f840b006e091a0a9c1c10f221f4c3d3817d0aba0a0c2d085d5046e0804101879d137a13d423d8151911204cc0f4414b857a0cbc08fc31102de2cdc04b827500f20baa063c035018e021443240c7810a0704112811f006a24242ae88c70416031c2ea82831119047e0428038806b0b0c01c811f006a048c4214035858600e407683d70bf200d40a585590956146459a414b823e233448a82c3007205ac487850503ea0f7419b88b50cfe0e4c2b786691215047e1618039023e052c0a6c1230fc5052e08f82c3007221bc2ae8853041605342ae884b04662bb40a5414d8416086c1118433109e0224434414b8aba19ac0b58868823f0b0c01c82250382047c098855d0246205410582370baa0a0c3fa41318246211208fc47d058600e408f865900da05ac2ae81c1044a04c443c88930416073a098c55d044a03042d1820b07ba232a08fc65900da17e4055847d119e082c44b83d7044a030405c85590aa212ac26e83ed116d030611280c0821b06f40da886c813b0514031809c812715944c5819f09d60432007c03900e6024c43c856501a6040443a821709ea12ac00d853b0636003a080c8791096034c3fa82250392080c1428891061202cc2c6858103b5034e42583d7023e19642f685f1015601b443a847b0315)) (q (ReplayFast.packedGroup 6 0x22aa010c00f004217b410b801b004e209c47b83bd0292006443088e3045a05ec03785a90ae6060408b4027803603943038217004e156427a8149003207a406f80e30192011412887cb0512013417d80ff0582122c05182f505e600a43cc8294804f085c0a48026808b0cc4022804b0d06167c1f5837311d2236c00e88588097075419b88c0808b23bc46e801d10b5010641287dd103a156c00ec1b70039008e1b9837911a10086007802300421d9402080210eca02143d787b9008a1984023c7790f6e04fc00e40458726021419887af07be022415b87b301061edc3d1849d060214140d140418cc2083a011c00f07be008c2ac862709560f4c00680c3007a181c3d982b70f721ec419287a3004b141418d81d10846126c130870d0aad008e1de800f07be00843dc83db09ea008c18d85650196189c25587a30f661ec415b84230a0a0cdc19282610e19008e1ed83df0f6e12740ea86830b3e009400687af06020fac15b84fd08f6033c1ea402181860f4c32d818480270cdc3d14011893605ba007c00f0022004c09381550fcd004e008800f02521e12008c013001e008c0088127004201040aa8808808303941ed8155100e200c0ea83010cfe0ea43fc856f08f614140eb8b13100100860aa87fe8023004c00780110abe049c01088088023004c007812701ca0c6c06f80e30102033440488030ff200443ec403f88420ba405f80b5076201ea018c09f091600c2011c0190027003c093801301861e843b0879b0abe10fc3ba81b5003a084c3cf401d87b6127423e85c88027049c007808502521d82007c00f004600fc00e85ed0326049c3f987e90fe21fdc282855f0025007601f812701861d7c3c5878f0f2a0e4c1dd83d90abe0074330879306020fac31b8aef047a010a01fc0e50019008e00c8022807301943294023810a003c09381290ebd007600e837b06fe223a00ec78d06e61e3a007c00f004619d401c801d007b030c1074039801e00e421f8675003a00be061802e8073008c007801d087e049c1ed8675018600343b4823b0ee21db41dd8301093a0ea40d1847b06e613f43b540238caa003e00785ed004600e401dc5610abe049c42340398bda00e409388470fca06f40be84f5042e0394064884110760f641b983b9003220d4180847d07d618e430e81508073049c2f680e5006619f433f861d0ade0324072821709ea17b40f480e304a204cc05b848b00da00d43ef87db02361f8201ac225036a1c2a019c1d5034a0cdc41f4023801e006e2b2801b09ea0144255400f804615642af8033001e083a019c64f01861984017c1270ee5008e011802f024e013c061800d0f8a1e0c3b987d50f9e08941c9847d0cb21f240368373034d00be093865b018619843b940238046049c1ed84f5004a030c006802f133a196423d806d006608942d183c90f9a069433985a080670f6c3bd878106020ea2017c3db0ed21d743b8830101e1009604b82308047049c32d8661018600343ae87630eda00461128010803f00443b1401d828a031409c821703cd006607280df01c60c4459b807916a6041414a40178a0a004e19b82ed03ad00460dc8140801f030c1e984aa80130c7c0438491007e05a2001c3231335000600780d3001e10fc00c80390caa00d4000862701d2000c00b8009003a004c00f89e50022111447a88f3093a27e200fc4db01ce02bc486855d1215004e00780190002000c009401d8312220a00bc0030072003c21f80190caa0004074803501ee050c0098053153d004e27384f5031e07b2001c00f003219540008039087e03b431380e9000600243fe81470022237c47a88f30026127444140138c4e239c47a80ed0ffa139c24384ab090613d400988ed065a017400b801d071e235402d82490216029458b401d8a6e11440224013823e0bb42ab40118246039a004c10d0286220c2ae88948007003c00c803901da10fc00086270ffa051c32a866301d2139c241803509ea072c07b8143154e2a7c0c7819102fe2b044d38a2d0852009409b85930b2a2c742b684e107ee0fec26b84d9002e2b0c00f852308b2058c55b8aaf013600cc097837704c5000601c80ed001e00643318655006a13d421f855900120f3c0b280110002040c001853306aa0cac011805301da279454b80f50cde2552001c0ed0cc6008c00940018022003c00c800902ca0f3c02383330ab200e407686630caa00d427a843f039605fc08180230026147401d8053142e270c54d8a9d07ee136432f812b084a0004001808e8027014c5484011801e006400484fd09ea063c0f68053001e10fc00c8655006a00e407686630ab200240b28103004613f427a801d0a3a2cb400b80bd031e00440c883cf00260d2c319851d0a6200e407680eb00aa0ed404f82ef08bd004e29980bd0666072c1d9806b002618cc020851d0a62083402a80fb12b2259c4b281af0096256a011c10d028616144418893044e073a00ec4fd031e15fa008c4f501a207b2004c00f0032002400e80110512097c24a81968023003c00c84f50caa00d401c80ed0cc610fc07b80e90286002400e81cb004600440298a9115362a4c4f285330a62147419d8a9715322a7448682910a020a9a008c0d503c6004427d4023801e006427a8039087e002400e81ed01da2c5a00ec07f02720652004c019001226f400e8597088a) (ReplayFast.packedGroup 6 0x7401181270f5e0bf40f540238ed20bf43b3401d932e004e00b8047001a01ec00e812703d60084303805507d618dc5778012803b005c023800d00f61dcc3b687670eca0f6c1bc83eb0c6e2bbc0214017803a01240e281b1006e003c01f80e500320bec18a8127004e181c1de8059002e008c47888d311ca0df415440238c0e0ef401183eb0c6e18e431d8aef0b160da42b8804d004a0754059830700a20b3402e401791ee23bc460801711d101664408877110e005c43f402781ca00dc02481b1003a00fc17d81270c0e026c18a805301c601dc0e283bd072e019c58985190a6211ec0c7802700be1004478805911b1017e46b88ef00b30de44bf402780be009c43b4049813a007201fc14500fe00c2015c48f079e053402484f900d200ac2334037806e024c00e4037803a003c01f80e5006e20943f588271016208424e81c900e900de00e814500c601fc04f82fb020a02740d880e5007e003c02c8037108e20fc03581a4806f00740078223039600fc03e83bb006e210440987f301ba0464041403787b2022c1bc803680fb007401f800f105e01f441a8337101d022e406882b0fda06f40354059803a0b0c045805880430034010408f84b20582044c1550425021e2b280a68107088c4dc4073836601ca023c07b008d01de03b848a80f703b406140598106049c03d88e3001e039445c88dd03920162041c00f00f6207441987ef00fa075441a407d8fde06f411186850aea26e4407407b81a60072001c06508d6000c1ce859712fd01e609a880880832cec4db40398fba15ac3fd403787d619042ba82aa806b0724101843280672c4c16e8036803b00cc00c8039008200740938850803b00640198039008200d409388b910ee007414288c0808300d457587db006a2bac3f4880f003a0a140d24039806600d45758819024e230a019c03900660104072885a8083049c01a8aeb01ca1f82019c03900820f6c00781c9006a08a40198111024e017c2e880e5050a23ba02fc0e5110100ce01c803515d600cc0728820806700e4020800f006a2bac101805f03561754577828501ca00ca02fcaeb01ca1fca020c039008203944354041806a00e4020808300f1010657580e5108100e600c803515d601ec007807d0a0a010401c8127050a0ef41ec803510ae217c24e830103460de442a8065062a028c58981b108f60f5201cc7dd044606e401c404180fa0cdc33e853d006a2bac03d800f03920e5c114844700be0444020856512560de41f2881b064624a2020c03515d601ec00781c900fa0cdc33e853d088e0444114805f0032010203ec03515d601f43f2812710c101f601a8aeb00f6006403e8083850a003c11481c90032049c040c3bd0222238c47b806f08fa0c040bd81530b520eac2d5407d801e2bac41a8827040606ac2eb85db0c3a167c03e8285108d01f61dd83d908fa0c041e483eb00da0de4082882a80f701ec3eb8127109101ee03c801903a6003c01a807b050a01e419b800f024e08a40e4867f0b7e19f42c58505006a0e5c00c887d004e07ec03780650402042203dc2290fd606fc01c4079806a2bac44381270fed01d610285dc80d7088c01c4027910e221443d8379004d00d60aa803480b705f40da8223040602e40d583ed0bae137430e8651133900d601a806b024e016c07288e480b701ac093803511d6044402788a310fe22ec02d81f280d700d441d80e5106e207c02788010fbe08a43f8881100bf06d401cc203039d00d600c882d006a049c01c805f0a7a003c07288dd10b622040b888bc80bf00e407288f0807304441ec8373064a00e429e800f0166005c45c8851061216242c6858b0a0e183c31c83a307d500e6192837307b20d6c088804f11c621844558309016616242c6858b0c1e18e402e83eb022a0b1418088d90a0e23dc1ce8074806b0064007882d006a039441087e110261fcc10181c90356175428680db03ed00d600783d906e600e402f85a10c6e0fac17d803100da005c3ed87e9101604d401a405f86b62bbc30b8337051609043f4849b04c205cc019403986e60f6441a87e51032209c3fb8203035617542ed86170b3e09041f5811504c20bec180882b0072211a02ec8eb115a23c202dc859034222ea02cc2050865010e093805900861dca02cc127025208ec3b9405587060de43d9405191ee093c46c404f8396003a026c8e3066e22e2025c7cf0abe1eca023c3bd07761da2009c0130f7100a63d780470f710096474866b11d5008606187b280370c442e7400f801e0084012887301ca17b43f5887711020ef44438029004e006c442402787b2156c01380e1066d00a60728881042e0dc41bc837310f6017c43f40278602006443e4025801e00840128873009e1e2403e887c804b008400780290f1100860128021001e22a4455802703aa0f6c341859f00960134426803f0ff60ef402888a1060203940a283eb114a01fc1bc8105113d014600c804a809b007400c88a080970084007879701860214022c1250ff500960228021001e0094080884c804b008400788ab07b6012c2ac804501ca22940aa831b006222643fd806d0a32141411688a306e60c940eb80250c32152430e847b0bd1012e0228021001e22ac010800f01ca229444c8505066e19fc2b785650a32075c45140458042003c3cb80298cb6030a013c8a90ab6))) (q (q (ReplayFast.packedGroup 5 0x741878519024223dc010803f013a0c540d8808f11ae014c1248143040a17744e281a901310076002888500462094007855910be05f400c88f7024214f428c81cd0041001602780050abe008c1f48129024e1dcc18d80930fca01e40388b3b0061001604a802d0646024c235827b0052008c06b84a70ab20fa4012891d1236284400288c5001e04f401c812500e204d43bc400586b60f7c15b815907b201ec3d787650f721a643cb87b10ef200741928589004e185c283824b05761e8c00281d6805b0d6c1ef8029073e0adc01180d707d2009418d8a0e804b0474012804480530a1432d802880070c8c4518859026a0f8c001402980520c8c23580650f320a241f3800280530c6c04983e90056003c014885710aa212401882490b96214412c8143155100ae4518859005301040184027816602441844025815a02c440f402381120554042803c804323a42ad88ea803f02844604015802a0d6c00583d3057a05bc04b8113076a102c01980a8802b196c0054013810a002e0058013002e013c00685f901b22c32009c00f0026008c0054013801600ac030800b802e01ec0068047004200940058029004d002e00981c5001e005c03d8043026a08a40278035001a086400f8b39002a002c037808d02762642010c02d001e005c03d800d004200da016c013038a003c1e7804f002e003403d831b002a00b4005843d011a096c04f401d8f621d9418487788027004c007801d0057005c027822e803b005c03d800d004a009c039801d005301ec006803707b200d42e3810f005d009601b83df056e0dcc093876a803b005c01282fb010e00aa009c00f003a004c011c017132e00a4006807b0cb217e403680ab00461e3c3be805b0f49008e32c806d002e265c014804f001a01ec1ec8b1308f6015c579804901760bec01680230f261e1c0e0806a80931f543ca8783025a0302014c07b00521e22011c13f075201ac3d44013802e01ec01a85c70602004c18a802280871de4093875c806f1ecc093876c8043005c03d8035004e2c4c23d8020806b1da409387ae80430f64017807b006a1edc3b287a306021274200811104560d3c0ce8020806b049c01a83010ee100be03d802f0f7100d609381d8805b1e0c3be8779006a1dda010c00d00f600dc09387b900421e8c282802c806f1dcc3b1823b005b07240ff40278ebe049c3c4401d803a005c013806100570bec006802c804f003c030802580260c8c011401d803a0c8c015401f8ee61db43af801f0ec9008e00b807b0046049c3dc80210f121e8c02981c902ea2ce42ee4023802e003403d87730eda1d7c3b28223003d00764cb807b002e) (ReplayFast.packedGroup 3 0x32007c0e50007196c00280030abe01ec0258155024e2102001c00511ba01ec0258093000a2204478853d009e22942ac885b001e05f417d82fd11a605540188821117a2cec0e685190005003e44088f10a7a013c452885b02fa055418d8821117a073428c802a800f211c2af8824800b001c0028023001e15842ad8827024a083a007c5c7024a04a44124007800a008c01d801d0ab6221c002801d0ab6003c1f3855900320c3c28c8121003e008401f831511b2001c029824902860814550810715550066002801d0ab6003c011801f03fa209c0e4822d0032020200ec00f000a23040e488850046209411581110ab2)) (q (ReplayFast.packedGroup 2 0x1600980070006005c0058765009e1fec40581f5000a2082009c007104d003e1088238801b000c00a87b3000b00140a540078006004a002c3d305460af400d816a8007001c0018129000a083a003c003000a083c01e8125010a001a002c0e50009001e003855b104d0016001800501f1000e00780030cb6) (q (ReplayFast.packedGroup 1 0x4a4009875f009e1d8400787630006002c0d58083008606f40048770801b004c0028129024e001c3b94005800600140928013001a002a009c003002d) (ReplayFast.packedGroup 0 0x4130002000c005800d000a17545778011051500160028127000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17931 : (runProg 6 (evenMask 217) (s17931,get4 s17931 0) p17931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h72 h79 h80 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s17931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1413,Z7240,Z1413,Z1413⟩,(R u49 Z2505 49),Z3689⟩,⟨⟨(R u72 Z286 72),(R (R Z5536 u87 87) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1821,Z7551,Z1821,Z1821⟩,(R u126 Z2762 126),Z3884⟩,⟨⟨(R u75 Z594 75),(R Z5782 u127 127),(R u75 Z594 75),(R u75 Z594 75)⟩,Z2044,Z3012,Z4450⟩,⟨⟨Z1108,Z6866,Z1108,Z1108⟩,Z2257,Z3375,Z4962⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5142 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u29 Z1483 29) u31 31),Z7494,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u49 Z2525 49),Z3725⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u80 80),(R Z5599 u96 96),(R (R u72 (R Z403 u71 71) 72) u80 80),(R (R u72 (R Z403 u71 71) 72) u80 80)⟩,⟨Z1853,Z7578,Z1853,Z1853⟩,(R u103 Z2816 103),Z4087⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z6533,(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R u72 Z2074 72),(R u124 Z3087 124),(R Z4530 u96 96)⟩,⟨⟨Z1155,Z6961,Z1155,Z1155⟩,(R u45 Z2298 45),Z3527,(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5182 u127 127),Z88,Z88⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2575,Z3764⟩,⟨⟨Z497,(R (R Z5659 u91 91) u96 96),Z497,Z497⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7631,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2872,(R Z4143 u91 91)⟩,⟨⟨(R Z933 u84 84),Z6761,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2159,(R u126 Z3195 126),Z4655⟩,⟨⟨Z1216,(R Z7094 u71 71),Z1216,Z1216⟩,(R u45 Z2336 45),Z3577,Z5022⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5463 u96 96) u127 127),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1765,Z7526,Z1765,Z1765⟩,(R u20 Z2647 20),Z3843⟩,⟨⟨(R u75 Z542 75),(R Z5721 u96 96),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1968,Z7732,Z1968,Z1968⟩,(R (R Z2968 u60 60) u62 62),(R Z4326 u96 96)⟩,⟨⟨(R u20 Z998 20),Z6812,(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z2211 u11 11),Z3284,Z4908⟩,⟨⟨Z1333,Z7213,Z1333,Z1333⟩,(R u16 Z2451 16),Z3632,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5126 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1418 20),Z7247,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2511 113),Z3696⟩,⟨⟨Z290,(R Z5546 u87 87),Z290,Z290⟩,⟨Z1826,Z7555,Z1826,Z1826⟩,(R u126 Z2771 126),Z4050⟩,⟨⟨Z605,(R Z5810 u127 127),Z605,Z605⟩,(R (R Z2055 u8 8) u39 39),(R Z3021 u60 60),(R (R Z4471 u91 91) u96 96)⟩,⟨⟨Z1119,Z6880,Z1119,Z1119⟩,(R Z2267 u60 60),Z3451,(R (R Z4968 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5152,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1505 29),Z7498,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49),Z3730⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z5604 u96 96),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1860,Z7589,Z1860,Z1860⟩,Z2843,Z4102⟩,⟨⟨(R u16 Z796 16),Z6625,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u109 Z2115 109),(R u124 Z3092 124),(R Z4538 u96 96)⟩,⟨⟨Z1164,Z6971,Z1164,Z1164⟩,(R u45 Z2306 45),Z3533,(R Z4998 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5420 u87 87) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1723,Z7514,Z1723,Z1723⟩,(R u49 Z2590 49),Z3793⟩,⟨⟨Z501,(R Z5688 u91 91),Z501,Z501⟩,⟨Z1937,Z7639,Z1937,Z1937⟩,Z2879,Z4155⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z6798,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,Z2170,(R u126 (R (R Z3208 u94 94) u125 125) 126),Z4675⟩,⟨⟨(R u29 Z1255 29),(R Z7107 u71 71),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u126 (R u109 Z2358 109) 126),Z3591,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5494,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1791 u39 39),Z7532,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u124 Z2662 124),Z3852⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R Z5734 u96 96),(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨Z1973,Z7807,Z1973,Z1973⟩,(R (R Z2972 u60 60) u62 62),Z4351⟩,⟨⟨(R u20 Z1002 20),Z6817,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2223,(R u124 Z3307 124),Z4912⟩,⟨⟨(R (R Z1355 u89 89) u94 94),Z7217,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u16 Z2455 16),Z3639,(R (R Z5103 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5131 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1425,Z7266,Z1425,Z1425⟩,(R u113 Z2515 113),Z3712⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5567 u87 87),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1832,Z7567,Z1832,Z1832⟩,Z2776,(R Z4066 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5856 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 (R u72 Z2060 72) 103),(R u124 Z3028 124),(R Z4495 u91 91)⟩,⟨⟨Z1137,Z6948,Z1137,Z1137⟩,(R u124 Z2278 124),Z3456,(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5160,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 Z1623 16),Z7502,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2551 113),Z3738⟩,⟨⟨Z475,Z5633,Z475,Z475⟩,⟨Z1866,Z7611,Z1866,Z1866⟩,Z2852,(R Z4118 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6747 u71 71),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2133,(R u124 Z3096 124),Z4570⟩,⟨⟨Z1201,(R Z7083 u71 71),Z1201,Z1201⟩,(R u109 Z2315 109),Z3563,(R Z5005 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5443 u91 91) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1735,Z7518,Z1735,Z1735⟩,(R u113 Z2604 113),Z3820⟩,⟨⟨Z505,(R Z5710 u96 96),Z505,Z505⟩,⟨Z1946,Z7695,Z1946,Z1946⟩,Z2889,Z4167⟩,⟨⟨(R u20 Z990 20),Z6803,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2182,(R Z3233 u31 31),Z4695⟩,⟨⟨Z1315,Z7203,Z1315,Z1315⟩,(R u109 Z2362 109),Z3596,Z5047⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5505 u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1799,Z7540,Z1799,Z1799⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R u16 Z577 16),(R (R Z5742 u96 96) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R u103 Z2024 103) u111 111),(R u126 (R u124 Z2983 124) 126),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R u20 Z1006 20),Z6823,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2242,Z3335,Z4917⟩,⟨⟨Z1362,Z7224,Z1362,Z1362⟩,(R (R Z2485 u80 80) u111 111),Z3645,(R Z5108 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5137 u91 91) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z7490,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,(R u113 Z2521 113),Z3718⟩,⟨⟨(R u72 Z395 72),(R (R Z5587 u91 91) u96 96),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1847,Z7572,Z1847,Z1847⟩,Z2783,(R Z4077 u96 96)⟩,⟨⟨Z715,Z6189,Z715,Z715⟩,(R u103 (R u72 Z2065 72) 103),(R u124 Z3082 124),(R Z4518 u96 96)⟩,⟨⟨(R Z1144 u85 85),Z6952,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u124 Z2285 124),Z3505,Z4981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5173,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨Z489,(R (R Z5654 u91 91) u96 96),Z489,Z489⟩,⟨Z1871,Z7619,Z1871,Z1871⟩,Z2860,(R Z4135 u87 87)⟩,⟨⟨Z926,Z6754,Z926,Z926⟩,Z2152,(R u124 Z3101 124),Z4603⟩,⟨⟨(R u20 Z1206 20),(R Z7087 u71 71),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u45 Z2330 45),Z3569,(R (R Z5011 u96 96) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5457 u96 96),Z141,Z141⟩,⟨Z1760,Z7522,Z1760,Z1760⟩,(R u113 Z2615 113),Z3829⟩,⟨⟨Z509,(R (R Z5716 u96 96) u127 127),Z509,Z509⟩,⟨Z1950,Z7717,Z1950,Z1950⟩,(R u49 Z2895 49),Z4175⟩,⟨⟨(R u20 Z994 20),Z6808,(R u20 Z994 20),(R u20 Z994 20)⟩,Z2188,Z3264,(R Z4718 u127 127)⟩,⟨⟨Z1327,Z7207,Z1327,Z1327⟩,(R u45 Z2383 45),Z3617,Z5089⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (R Z5527 u87 87) u91 91),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1815,Z7544,Z1815,Z1815⟩,(R (R Z2731 u85 85) u125 125),Z3880⟩,⟨⟨(R u16 Z582 16),Z5756,(R u16 Z582 16),(R u16 Z582 16)⟩,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R u126 Z2989 126),(R Z4422 u91 91)⟩,⟨⟨(R u20 Z1010 20),Z6834,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z2247,Z3352,(R Z4955 u96 96)⟩,⟨⟨(R Z1382 u31 31),Z7234,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2493 49),Z3672,(R Z5115 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5121,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1414,Z7241,Z1414,Z1414⟩,(R u113 Z2506 113),Z3690⟩,⟨⟨(R u72 Z287 72),(R (R Z5537 u87 87) u96 96),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1822,Z7552,Z1822,Z1822⟩,Z2764,Z3885⟩,⟨⟨(R u75 Z599 75),(R Z5801 u127 127),(R u75 Z599 75),(R u75 Z599 75)⟩,Z2047,Z3017,Z4451⟩,⟨⟨Z1111,Z6868,Z1111,Z1111⟩,Z2260,Z3380,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5143 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1501 29),Z7495,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2527 49),Z3726⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u80 80),(R Z5601 u96 96),(R (R u72 (R Z404 u71 71) 72) u80 80),(R (R u72 (R Z404 u71 71) 72) u80 80)⟩,⟨Z1854,Z7582,Z1854,Z1854⟩,(R u103 Z2819 103),Z4094⟩,⟨⟨(R u16 Z789 16),Z6537,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u72 Z2075 72),(R u124 Z3088 124),(R Z4531 u96 96)⟩,⟨⟨Z1158,Z6967,Z1158,Z1158⟩,(R u45 Z2299 45),Z3528,(R (R Z4991 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5183,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2578 49),Z3765⟩,⟨⟨Z498,(R (R (R Z5662 u91 91) u96 96) u127 127),Z498,Z498⟩,⟨Z1924,Z7632,Z1924,Z1924⟩,Z2873,(R Z4146 u96 96)⟩,⟨⟨(R u20 Z941 20),Z6793,(R u20 Z941 20),(R u20 Z941 20)⟩,Z2160,(R u126 (R Z3205 u125 125) 126),Z4658⟩,⟨⟨(R u20 Z1219 20),(R Z7095 u71 71),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u45 Z2338 45),Z3578,Z5024⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5468,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1786 u39 39),Z7528,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2649 u60 60),Z3847⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R (R Z5724 u96 96) u127 127),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨Z1969,Z7740,Z1969,Z1969⟩,(R (R Z2969 u60 60) u62 62),Z4330⟩,⟨⟨(R u20 Z999 20),Z6813,(R u20 Z999 20),(R u20 Z999 20)⟩,(R Z2212 u11 11),(R (R Z3285 u60 60) u62 62),(R Z4909 u91 91)⟩,⟨⟨Z1347,Z7214,Z1347,Z1347⟩,Z2452,Z3633,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5127 u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1419,Z7250,Z1419,Z1419⟩,(R u113 Z2512 113),Z3707⟩,⟨⟨Z293,(R (R Z5550 u87 87) u127 127),Z293,Z293⟩,⟨Z1827,Z7556,Z1827,Z1827⟩,Z2773,Z4051⟩,⟨⟨Z606,Z5843,Z606,Z606⟩,(R Z2056 u8 8),(R Z3022 u60 60),(R Z4474 u91 91)⟩,⟨⟨Z1121,(R Z6887 u71 71),Z1121,Z1121⟩,(R Z2268 u60 60),Z3452,(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5156 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1506 29),Z7499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨Z459,(R (R Z5607 u96 96) u127 127),Z459,Z459⟩,⟨Z1863,Z7590,Z1863,Z1863⟩,Z2844,Z4103⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6649,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2116 109),(R u124 Z3093 124),(R Z4539 u96 96)⟩,⟨⟨Z1167,Z6991,Z1167,Z1167⟩,(R u45 Z2309 45),Z3536,(R (R Z5001 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5426 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1729,Z7515,Z1729,Z1729⟩,(R u49 Z2591 49),Z3799⟩,⟨⟨Z502,(R Z5693 u91 91),Z502,Z502⟩,⟨Z1940,Z7642,Z1940,Z1940⟩,Z2881,Z4162⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6799,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2171,(R u126 (R (R Z3209 u94 94) u125 125) 126),Z4679⟩,⟨⟨Z1307,(R Z7110 u71 71),Z1307,Z1307⟩,(R u109 Z2359 109),Z3593,Z5042⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),(R Z5498 u127 127),(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,⟨(R u103 Z1796 103),Z7533,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u124 Z2671 124),Z3854⟩,⟨⟨(R (R u75 Z562 75) u91 91),(R (R Z5737 u96 96) u127 127),(R (R u75 Z562 75) u91 91),(R (R u75 Z562 75) u91 91)⟩,Z1974,(R u126 (R u124 Z2973 124) 126),Z4352⟩,⟨⟨(R u20 Z1003 20),Z6818,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u75 Z2224 75),Z3318,Z4914⟩,⟨⟨(R (R Z1356 u89 89) u94 94),Z7220,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2456,Z3641,(R (R Z5104 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5132 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1427 20),Z7271,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2516 113),Z3713⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z5572 u87 87),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1833,Z7568,Z1833,Z1833⟩,(R u126 Z2777 126),(R Z4067 u87 87)⟩,⟨⟨Z671,(R Z5859 u127 127),Z671,Z671⟩,(R u103 Z2062 103),(R u124 Z3033 124),(R Z4498 u91 91)⟩,⟨⟨Z1140,Z6949,Z1140,Z1140⟩,(R u124 Z2280 124),Z3488,(R Z4975 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5161,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 Z1625 16),Z7503,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2552 113),Z3739⟩,⟨⟨Z478,Z5638,Z478,Z478⟩,⟨Z1868,Z7612,Z1868,Z1868⟩,Z2856,(R Z4119 u127 127)⟩,⟨⟨Z883,Z6750,Z883,Z883⟩,Z2136,(R u124 Z3097 124),(R Z4587 u127 127)⟩,⟨⟨(R u20 Z1202 20),(R Z7084 u71 71),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2322 109),Z3564,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z5449 u91 91),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1736,Z7519,Z1736,Z1736⟩,(R u113 Z2605 113),Z3822⟩,⟨⟨Z506,(R Z5711 u96 96),Z506,Z506⟩,⟨Z1947,Z7696,Z1947,Z1947⟩,Z2890,Z4170⟩,⟨⟨(R u20 Z991 20),Z6805,(R u20 Z991 20),(R u20 Z991 20)⟩,Z2183,(R Z3234 u31 31),Z4696⟩,⟨⟨Z1321,Z7204,Z1321,Z1321⟩,(R u126 (R u109 Z2363 109) 126),Z3613,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5510 u87 87) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u103 Z1808 103),Z7541,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨(R u16 Z578 16),(R Z5743 u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,(R (R u103 (R Z2025 u71 71) 103) u111 111),(R u126 (R u124 Z2984 124) 126),(R Z4402 u87 87)⟩,⟨⟨(R u20 Z1007 20),Z6828,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2243,Z3337,(R Z4920 u127 127)⟩,⟨⟨Z1369,Z7227,Z1369,Z1369⟩,(R (R Z2486 u80 80) u111 111),Z3647,(R Z5109 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5138 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1469 29),Z7491,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2522,Z3719⟩,⟨⟨(R u72 Z398 72),(R Z5593 u91 91),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1848,Z7575,Z1848,Z1848⟩,Z2787,(R Z4078 u96 96)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z6201,(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R u103 (R u72 Z2066 72) 103),(R u124 Z3083 124),(R Z4519 u96 96)⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z6953,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2286,Z3508,Z4982⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5177 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7507,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2556 113),Z3761⟩,⟨⟨Z492,(R (R Z5656 u91 91) u96 96),Z492,Z492⟩,⟨(R u45 Z1879 45),Z7620,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2864,Z4138⟩,⟨⟨(R Z930 u84 84),Z6755,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2156,(R u124 Z3104 124),(R Z4619 u127 127)⟩,⟨⟨(R u20 Z1208 20),(R Z7088 u71 71),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u45 Z2331 45),Z3572,Z5014⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5458 u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1761,Z7523,Z1761,Z1761⟩,(R u113 Z2616 113),Z3830⟩,⟨⟨Z510,(R Z5718 u96 96),Z510,Z510⟩,⟨Z1957,Z7726,Z1957,Z1957⟩,(R (R Z2942 u89 89) u125 125),(R Z4186 u127 127)⟩,⟨⟨(R u20 Z995 20),Z6809,(R u20 Z995 20),(R u20 Z995 20)⟩,Z2189,Z3272,(R Z4719 u127 127)⟩,⟨⟨Z1328,Z7208,Z1328,Z1328⟩,(R u45 Z2385 45),Z3618,(R Z5090 u91 91)⟩⟩,⟨⟨⟨Z281,(R (R Z5532 u87 87) u96 96),Z281,Z281⟩,⟨Z1818,Z7545,Z1818,Z1818⟩,Z2734,Z3881⟩,⟨⟨(R u16 Z583 16),Z5769,(R u16 Z583 16),(R u16 Z583 16)⟩,Z2030,(R u126 Z2990 126),(R Z4426 u96 96)⟩,⟨⟨(R u20 Z1011 20),Z6838,(R u20 Z1011 20),(R u20 Z1011 20)⟩,Z2249,Z3357,Z4957⟩,⟨⟨(R (R Z1383 u11 11) u31 31),Z7237,(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,(R u49 Z2496 49),Z3674,(R Z5116 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5122,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z1415 20),Z7244,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2507 113),Z3691⟩,⟨⟨(R u72 Z288 72),(R (R Z5538 u87 87) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1823,Z7553,Z1823,Z1823⟩,(R u126 Z2768 126),Z3886⟩,⟨⟨(R u75 Z600 75),Z5802,(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R Z2052 u8 8) u39 39),Z3018,(R Z4466 u127 127)⟩,⟨⟨Z1116,Z6871,Z1116,Z1116⟩,(R Z2263 u60 60),Z3382,(R Z4966 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5144 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1502 29),Z7496,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2528 49),Z3727⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z5602 u96 96),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1856,Z7583,Z1856,Z1856⟩,(R (R Z2835 u87 87) u127 127),Z4095⟩,⟨⟨(R u16 Z790 16),Z6541,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u45 Z2084 45),(R u124 Z3089 124),(R Z4534 u96 96)⟩,⟨⟨Z1160,Z6968,Z1160,Z1160⟩,(R u45 Z2303 45),Z3530,(R Z4996 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5186 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨Z499,(R Z5668 u91 91),Z499,Z499⟩,⟨Z1925,Z7636,Z1925,Z1925⟩,Z2875,(R Z4147 u96 96)⟩,⟨⟨Z962,Z6794,Z962,Z962⟩,Z2161,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z4671 u127 127)⟩,⟨⟨(R u72 Z1243 72),(R Z7097 u71 71),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u109 Z2356 109),Z3579,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5476,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1788 u39 39),Z7530,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z2659 124),Z3848⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z5732 u96 96),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1971,Z7747,Z1971,Z1971⟩,(R Z2970 u60 60),Z4346⟩,⟨⟨(R u20 Z1000 20),Z6815,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R Z2214 u11 11),(R u126 (R u124 Z3301 124) 126),(R Z4910 u96 96)⟩,⟨⟨Z1349,Z7215,Z1349,Z1349⟩,(R u16 Z2453 16),Z3635,(R Z5101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5128 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1421 20),Z7258,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2513 113),Z3708⟩,⟨⟨Z298,(R Z5554 u87 87),Z298,Z298⟩,⟨Z1829,Z7558,Z1829,Z1829⟩,(R u126 Z2774 126),Z4062⟩,⟨⟨Z607,(R Z5846 u127 127),Z607,Z607⟩,(R u103 Z2057 103),(R Z3023 u60 60),(R Z4475 u91 91)⟩,⟨⟨Z1133,Z6903,Z1133,Z1133⟩,(R u124 Z2271 124),Z3454,(R Z4972 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1508 29),Z7500,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113),Z3735⟩,⟨⟨Z471,Z5612,Z471,Z471⟩,⟨Z1864,Z7591,Z1864,Z1864⟩,Z2846,Z4106⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2121 109),(R u124 Z3094 124),(R (R Z4550 u96 96) u127 127)⟩,⟨⟨(R Z1170 u31 31),(R Z7039 u71 71),(R Z1170 u31 31),(R Z1170 u31 31)⟩,(R u45 Z2312 45),Z3538,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R Z5432 u96 96),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1733,Z7516,Z1733,Z1733⟩,(R u113 Z2602 113),Z3813⟩,⟨⟨Z503,(R Z5698 u91 91),Z503,Z503⟩,⟨Z1943,Z7661,Z1943,Z1943⟩,Z2884,Z4163⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6800,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,Z2176,Z3216,(R Z4691 u127 127)⟩,⟨⟨Z1309,(R Z7124 u71 71),Z1309,Z1309⟩,(R u109 Z2360 109),Z3594,Z5043⟩⟩,⟨⟨⟨Z247,Z5499,Z247,Z247⟩,⟨(R u103 Z1797 103),Z7534,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2677 u84 84),Z3855⟩,⟨⟨Z565,(R Z5738 u96 96),Z565,Z565⟩,Z1976,(R u124 Z2976 124),Z4354⟩,⟨⟨(R u20 Z1004 20),Z6821,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u75 Z2235 75),Z3326,Z4915⟩,⟨⟨(R (R Z1358 u89 89) u94 94),Z7221,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R (R Z2483 u80 80) u111 111),Z3642,(R Z5105 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5133 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1430 20),Z7290,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2517 113),Z3715⟩,⟨⟨(R u72 Z391 72),(R Z5577 u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1835,Z7570,Z1835,Z1835⟩,(R u126 Z2778 126),Z4070⟩,⟨⟨(R u16 Z682 16),(R Z5865 u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u103 (R u72 Z2063 72) 103),(R (R Z3051 u91 91) u127 127),(R (R Z4510 u91 91) u127 127)⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z6950,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R u124 Z2282 124),Z3493,(R (R Z4978 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5164 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u16 Z1626 16),Z7504,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨Z486,Z5643,Z486,Z486⟩,⟨Z1869,Z7615,Z1869,Z1869⟩,Z2857,Z4130⟩,⟨⟨(R u20 Z894 20),Z6751,(R u20 Z894 20),(R u20 Z894 20)⟩,Z2150,(R u124 Z3098 124),Z4595⟩,⟨⟨Z1203,(R Z7085 u71 71),Z1203,Z1203⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3566,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z5454 u96 96),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1749,Z7520,Z1749,Z1749⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨Z507,(R Z5712 u96 96),Z507,Z507⟩,⟨Z1948,Z7704,Z1948,Z1948⟩,Z2892,Z4171⟩,⟨⟨(R u20 Z992 20),Z6806,(R u20 Z992 20),(R u20 Z992 20)⟩,Z2185,(R Z3235 u31 31),(R Z4706 u127 127)⟩,⟨⟨Z1322,Z7205,Z1322,Z1322⟩,(R u109 Z2364 109),Z3614,(R Z5053 u127 127)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z5516 u87 87),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u103 Z1809 103),Z7542,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨Z580,(R (R Z5746 u96 96) u127 127),Z580,Z580⟩,(R (R u103 (R Z2027 u71 71) 103) u111 111),(R u126 (R u124 Z2985 124) 126),(R Z4403 u87 87)⟩,⟨⟨(R u20 Z1008 20),Z6832,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2244,Z3339,Z4953⟩,⟨⟨Z1375,Z7228,Z1375,Z1375⟩,(R u49 Z2490 49),Z3649,(R Z5110 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5139 u96 96),Z35,Z35⟩,⟨(R u29 Z1477 29),Z7492,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2523 49),Z3722⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R (R Z5597 u91 91) u127 127),(R (R u72 (R Z400 u71 71) 72) u80 80),(R (R u72 (R Z400 u71 71) 72) u80 80)⟩,⟨Z1850,Z7576,Z1850,Z1850⟩,Z2796,(R Z4079 u96 96)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6203,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u72 Z2071 72),(R u124 Z3085 124),(R Z4526 u96 96)⟩,⟨⟨Z1149,Z6958,Z1149,Z1149⟩,(R u124 Z2288 124),Z3510,Z4986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5178,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2557 113),Z3762⟩,⟨⟨Z495,(R (R Z5657 u91 91) u96 96),Z495,Z495⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7622,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2866,Z4139⟩,⟨⟨(R Z931 u84 84),Z6757,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2157,(R u45 (R u29 Z3121 29) 45),Z4651⟩,⟨⟨Z1210,(R Z7089 u71 71),Z1210,Z1210⟩,(R u45 Z2333 45),Z3574,Z5016⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5459 u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1762,Z7524,Z1762,Z1762⟩,(R u113 Z2617 113),Z3832⟩,⟨⟨Z511,(R Z5719 u96 96),Z511,Z511⟩,⟨Z1962,Z7729,Z1962,Z1962⟩,Z2946,(R Z4187 u127 127)⟩,⟨⟨(R u20 Z996 20),Z6810,(R u20 Z996 20),(R u20 Z996 20)⟩,Z2197,Z3273,Z4906⟩,⟨⟨Z1329,Z7209,Z1329,Z1329⟩,(R u45 Z2394 45),Z3619,(R Z5091 u96 96)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z5533 u87 87) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1819,Z7546,Z1819,Z1819⟩,Z2750,Z3882⟩,⟨⟨(R u16 Z584 16),Z5774,(R u16 Z584 16),(R u16 Z584 16)⟩,Z2041,(R u126 Z2991 126),Z4446⟩,⟨⟨(R u29 Z1044 29),Z6862,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2253,Z3359,Z4960⟩,⟨⟨(R (R Z1385 u11 11) u31 31),Z7238,(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,(R u49 Z2497 49),Z3675,Z5117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5123,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1416,Z7246,Z1416,Z1416⟩,(R u113 Z2510 113),Z3692⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5541 u87 87) u96 96) u127 127),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1824,Z7554,Z1824,Z1824⟩,(R u126 Z2769 126),Z3888⟩,⟨⟨(R u75 Z601 75),Z5807,(R u75 Z601 75),(R u75 Z601 75)⟩,(R (R Z2053 u8 8) u39 39),(R Z3020 u60 60),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z1117,Z6873,Z1117,Z1117⟩,(R Z2266 u60 60),Z3385,(R (R Z4967 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5147 u96 96) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1503 29),Z7497,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z3729⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5603 u96 96),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1859,Z7587,Z1859,Z1859⟩,Z2840,Z4099⟩,⟨⟨(R u16 Z793 16),Z6565,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u109 Z2110 109),(R u124 Z3091 124),(R Z4535 u96 96)⟩,⟨⟨Z1161,Z6970,Z1161,Z1161⟩,(R u45 Z2305 45),Z3531,(R Z4997 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5189 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7513,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2589 49),Z3771⟩,⟨⟨Z500,(R Z5675 u91 91),Z500,Z500⟩,⟨Z1936,Z7637,Z1936,Z1936⟩,Z2878,Z4151⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z6795,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,Z2162,(R u126 (R (R Z3207 u94 94) u125 125) 126),Z4674⟩,⟨⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z7099 u71 71),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,(R u109 Z2357 109),Z3589,Z5037⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5489,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1789,Z7531,Z1789,Z1789⟩,Z2660,Z3850⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5733 u96 96),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1972,Z7775,Z1972,Z1972⟩,(R Z2971 u62 62),Z4350⟩,⟨⟨(R u20 Z1001 20),Z6816,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z2215 u11 11),(R u126 (R u124 Z3302 124) 126),Z4911⟩,⟨⟨(R (R Z1354 u89 89) u94 94),Z7216,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u16 Z2454 16),Z3637,(R Z5102 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5129 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1424 20),Z7265,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2514 113),Z3710⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R Z5566 u87 87),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1830,Z7563,Z1830,Z1830⟩,(R u126 Z2775 126),Z4063⟩,⟨⟨(R Z617 u80 80),Z5853,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u103 Z2059 103),(R Z3024 u60 60),(R Z4494 u91 91)⟩,⟨⟨Z1134,Z6946,Z1134,Z1134⟩,(R u124 Z2276 124),Z3455,(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5159,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u16 Z1622 16),Z7501,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u113 Z2550 113),Z3737⟩,⟨⟨Z472,Z5620,Z472,Z472⟩,⟨Z1865,Z7604,Z1865,Z1865⟩,Z2847,Z4107⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6717,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2122 109),(R u124 Z3095 124),(R (R Z4551 u96 96) u127 127)⟩,⟨⟨(R Z1172 u31 31),(R Z7082 u71 71),(R Z1172 u31 31),(R Z1172 u31 31)⟩,(R u109 Z2314 109),Z3540,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5438,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1734,Z7517,Z1734,Z1734⟩,(R u113 Z2603 113),Z3816⟩,⟨⟨Z504,(R (R Z5701 u91 91) u127 127),Z504,Z504⟩,⟨Z1945,Z7677,Z1945,Z1945⟩,Z2885,Z4166⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z6801,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,Z2178,Z3232,Z4694⟩,⟨⟨Z1310,Z7202,Z1310,Z1310⟩,(R u126 (R u109 Z2361 109) 126),Z3595,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5502 u127 127),Z267,Z267⟩,⟨(R u103 Z1798 103),Z7539,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2681,Z3856⟩,⟨⟨(R u16 Z576 16),(R Z5739 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u103 Z2006 103),(R u126 Z2978 126),(R (R Z4374 u87 87) u91 91)⟩,⟨⟨(R u20 Z1005 20),Z6822,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z2236 u111 111),Z3333,Z4916⟩,⟨⟨(R Z1359 u94 94),Z7223,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R (R Z2484 u80 80) u111 111),Z3644,(R Z5106 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5134 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u124 Z1455 124),Z7489,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2519 113),Z3716⟩,⟨⟨(R u72 Z392 72),(R (R Z5580 u87 87) u127 127),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1836,Z7571,Z1836,Z1836⟩,(R u126 Z2780 126),(R Z4075 u91 91)⟩,⟨⟨Z696,Z5989,Z696,Z696⟩,(R u103 Z2064 103),(R u124 Z3080 124),(R Z4514 u96 96)⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z6951,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u124 Z2284 124),Z3501,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5172,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1628 u31 31),Z7505,(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨Z488,(R Z5646 u127 127),Z488,Z488⟩,⟨Z1870,Z7617,Z1870,Z1870⟩,Z2859,(R Z4134 u87 87)⟩,⟨⟨Z908,Z6753,Z908,Z908⟩,Z2151,(R u124 Z3099 124),Z4599⟩,⟨⟨Z1205,(R Z7086 u71 71),Z1205,Z1205⟩,Z2329,Z3568,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5455 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1759,Z7521,Z1759,Z1759⟩,(R u113 Z2614 113),Z3826⟩,⟨⟨Z508,(R Z5713 u96 96),Z508,Z508⟩,⟨Z1949,Z7711,Z1949,Z1949⟩,Z2893,Z4174⟩,⟨⟨(R u20 Z993 20),Z6807,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2186,(R Z3237 u31 31),(R Z4707 u127 127)⟩,⟨⟨Z1323,Z7206,Z1323,Z1323⟩,(R u126 (R u109 Z2365 109) 126),Z3615,(R Z5088 u87 87)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R (R Z5521 u87 87) u91 91) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u103 Z1810 103),Z7543,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2719 113),Z3875⟩,⟨⟨Z581,(R (R Z5749 u96 96) u127 127),Z581,Z581⟩,(R (R u103 (R Z2028 u71 71) 103) u111 111),(R u124 Z2988 124),(R Z4406 u87 87)⟩,⟨⟨(R u20 Z1009 20),Z6833,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2246,Z3351,(R Z4954 u91 91)⟩,⟨⟨(R (R Z1381 u11 11) u31 31),Z7232,(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,(R u49 Z2492 49),Z3671,(R (R Z5114 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5141 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1478 29),Z7493,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2524 49),Z3724⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u80 80),(R Z5598 u96 96),(R (R u72 (R Z401 u71 71) 72) u80 80),(R (R u72 (R Z401 u71 71) 72) u80 80)⟩,⟨Z1852,Z7577,Z1852,Z1852⟩,(R Z2808 u39 39),Z4083⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z6353,(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,(R u72 Z2072 72),(R u124 Z3086 124),(R Z4527 u96 96)⟩,⟨⟨Z1154,Z6960,Z1154,Z1154⟩,Z2290,Z3512,Z4987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5179,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨Z496,(R (R Z5658 u91 91) u96 96),Z496,Z496⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7629,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2870,(R Z4142 u91 91)⟩,⟨⟨(R Z932 u84 84),Z6758,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2158,(R u45 (R u29 Z3124 29) 45),Z4654⟩,⟨⟨(R u20 Z1212 20),(R Z7090 u71 71),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2334 45),Z3575,Z5017⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5460 u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1763,Z7525,Z1763,Z1763⟩,Z2626,Z3842⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z5720 u96 96),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1963,Z7731,Z1963,Z1963⟩,(R (R Z2967 u60 60) u62 62),(R Z4314 u87 87)⟩,⟨⟨(R u20 Z997 20),Z6811,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2210,Z3274,(R Z4907 u87 87)⟩,⟨⟨Z1330,Z7210,Z1330,Z1330⟩,Z2435,Z3620,Z5095⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z5535 u87 87) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1820,Z7549,Z1820,Z1820⟩,Z2757,Z3883⟩,⟨⟨(R u75 Z593 75),Z5779,(R u75 Z593 75),(R u75 Z593 75)⟩,Z2042,Z2999,Z4447⟩,⟨⟨Z1095,Z6863,Z1095,Z1095⟩,Z2255,Z3372,Z4961⟩,⟨⟨(R (R Z1386 u11 11) u31 31),Z7239,(R (R Z1386 u11 11) u31 31),(R (R Z1386 u11 11) u31 31)⟩,(R u49 Z2499 49),Z3677,Z5118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17931 ok17931)
