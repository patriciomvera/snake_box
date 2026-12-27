import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s36010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958123) (lf 118756651761676) (lf 57349)) (node (lf 10330573028832560988180) (lf 3342711) (lf 8560226107782356140102) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 7822203192758487072784) (lf 4362543129) (lf 4362543129)) (node (lf 14430134419) (lf 7896107283534492270646) (lf 14430134419) (lf 14430134419))) (node (node (lf 11208417415) (lf 16577896681) (lf 9933160468) (lf 11208417415)) (node (lf 1035927981531652258) (lf 954852741401444376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581121) (lf 7084360455804573614104) (lf 1581121) (lf 1581121)) (node (lf 53332287234073) (lf 1044920335231418382) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9961448974183116652550) (lf 3326231) (lf 130854232637496) (lf 9961448974183116652550)) (node (lf 1433647) (lf 783720904101576748) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 918839887569453120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843423) (lf 1044931880975925296) (lf 1843423) (lf 1843423))) (node (node (lf 83418980840614172431630340) (lf 3195211) (lf 8781695104366632828964) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 963880277192015939) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344237589254090412032012) (lf 7084369473998944649260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 1335431) (lf 15638077617) (lf 7969786150348663422988) (lf 1335431)) (node (lf 972878684850651272) (lf 89620667826192) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 7822284257551779889168) (lf 516139) (lf 516139)) (node (lf 117112149942421) (lf 7822338331533634011208) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 900799099506311300) (lf 15906611389) (lf 90170020102166) (lf 900799099506311300)) (node (lf 7046832165) (lf 107214061928494) (lf 7046832165) (lf 7046832165)) (node (lf 565315) (lf 7896107267041817853976) (lf 565315) (lf 565315)) (node (lf 14564368585) (lf 747682760361295894) (lf 14564368585) (lf 14564368585))) (node (node (lf 11745222791) (lf 3326247) (lf 129756331606096) (lf 11745222791)) (node (lf 131403519221903) (lf 1008900880973979692) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877828) (lf 6715389548831227346974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 12987084341976450662480) (lf 1107993270875504708) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 882796795020214310) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 1008922877850550356) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898083468) (lf 6715425586424339398702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257831) (lf 7231916385199915925512) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 2483200005) (lf 1108019665060905138) (lf 1044912087954685964) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 918813493921603600) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 819740904289386520) (lf 1548349) (lf 1548349)) (node (lf 48934106488855) (lf 792718755695558664) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 42334217707533) (lf 3285391) (lf 107763145932836) (lf 42334217707533)) (node (lf 11745452171) (lf 112163273539660) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 1008893188419354654) (lf 117111747322053) (lf 117111747322053)) (node (lf 12765570287955020955674) (lf 13288824902) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 10035389090457605750792) (lf 3359031) (lf 6494001601647080685604) (lf 10035389090457605750792)) (node (lf 4362477615) (lf 918833285130903604) (lf 4362477615) (lf 4362477615)) (node (lf 128106595131529) (lf 8264952079822667284510) (lf 128106595131529) (lf 128106595131529)) (node (lf 843811) (lf 118757658722392) (lf 843811) (lf 843811))) (node (node (lf 100615582834835) (lf 3440993) (lf 891809491833110576) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 774704907478728720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978770662473870) (lf 8265006131814288850990) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449976939) (lf 882780302345797640) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1543577607) (lf 16443547861) (lf 7674593210272011567118) (lf 1543577607)) (node (lf 29140078338053) (lf 774708756306296856) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 8264852997332330070040) (lf 4362592303) (lf 4362592303)) (node (lf 9076798002144061571270) (lf 882782497342185484) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 112710479093893) (lf 3195149) (lf 130853024677926) (lf 112710479093893)) (node (lf 130304007577771) (lf 878300893987373086) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 963865988238589998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045))) (node (node (lf 936845489248239752) (lf 3522881) (lf 8707691955289546227748) (lf 936845489248239752)) (node (lf 12953460881) (lf 918839888039215168) (lf 12953460881) (lf 12953460881)) (node (lf 15772262603) (lf 8265060166213724373022) (lf 15772262603) (lf 15772262603)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851))) (node (node (lf 7896026205551489900690) (lf 3309933) (lf 972878683172438072) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7895918111459421437968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843409) (lf 7896071253637961613364) (lf 1843409) (lf 1843409)) (node (lf 15906726061) (lf 1098953084459974664) (lf 15906726061) (lf 15906726061))))) (node (node (node (node (lf 90119) (lf 1958063) (lf 135249326424076) (lf 90119)) (node (lf 101715094462613) (lf 3416479) (lf 972886379753832518) (lf 101715094462613)) (node (lf 106115288719513) (lf 7084360451406527102992) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972254741) (lf 7896161326730020814902) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1677860873) (lf 16577798329) (lf 7969732111551181389844) (lf 1677860873)) (node (lf 3288653861) (lf 963853888912908312) (lf 3288653861) (lf 3288653861)) (node (lf 11806492703664705601592) (lf 7896017195049270280216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12691792317210304249880) (lf 738675560972320788) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9731956875) (lf 3490073) (lf 114362363281476) (lf 9731956875)) (node (lf 61026049810471) (lf 864785697394393132) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745223) (lf 918844285615964232) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826975) (lf 96767426166832) (lf 1826975) (lf 1826975))) (node (node (lf 117108525670547) (lf 3457357) (lf 6789194543922755797030) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 954875276826345539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114897932) (lf 7379562415175108132908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1597579) (lf 130857723101360) (lf 8781478918390379118604) (lf 1597579)) (node (lf 1269907) (lf 774708755769425936) (lf 1269907) (lf 1269907)) (node (lf 11584834534455200006170) (lf 7822320286348798918672) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 134704738771093) (lf 8265105225299742343240) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1138699) (lf 15839494332) (lf 130851950936086) (lf 1138699)) (node (lf 3825606665) (lf 100066498150454) (lf 3825606665) (lf 3825606665)) (node (lf 1614019) (lf 8265060162915189489688) (lf 1614019) (lf 1614019)) (node (lf 15101272217) (lf 1044920335768289302) (lf 15101272217) (lf 15101272217))) (node (node (lf 9346855575561) (lf 3440941) (lf 135254426697816) (lf 9346855575561)) (node (lf 131404458746023) (lf 878307492130979886) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147973) (lf 7822194193255813709854) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 972886381565771846) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1237015) (lf 3211609) (lf 936839990548758566) (lf 1237015)) (node (lf 9002857885867424759972) (lf 5829855753602429288464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040730823) (lf 7822230230848925761582) (lf 16040730823) (lf 16040730823)) (node (lf 16577781959) (lf 8560081958509419560968) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 10000343173) (lf 1675403390463279156) (lf 96766553096206) (lf 10000343173)) (node (lf 999903581552459926) (lf 954870333050617872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 954848893110747160) (lf 12953559221) (lf 12953559221)) (node (lf 103366625961301253300994070) (lf 972862740790706184) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 86321394720907) (lf 3350935) (lf 127554355527716) (lf 86321394720907)) (node (lf 1417261) (lf 117658213859363) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 864785696924631084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810587) (lf 15570526312) (lf 1810587) (lf 1810587))) (node (node (lf 114908697059469) (lf 3522871) (lf 8560036937906308562980) (lf 114908697059469)) (node (lf 3288702993) (lf 963869282075697204) (lf 3288702993) (lf 3288702993)) (node (lf 128107668906121) (lf 8264961087021922041886) (lf 128107668906121) (lf 128107668906121)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 118208171548823) (lf 3539297) (lf 8707836077074692112432) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 864776900026302480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750395921) (lf 7822338317239982850094) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726059) (lf 891787501600555016) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2617368583) (lf 16443416757) (lf 972855593428254734) (lf 2617368583)) (node (lf 1026919682631049378) (lf 783709902542848024) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 7527046284777389129752) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061472918) (lf 936833944040112140) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7526974222789667537028) (lf 3211535) (lf 107763951239216) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 878307491057238046) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 900818891990171700) (lf 13490512007) (lf 13490512007)) (node (lf 1810645) (lf 828753601303609382) (lf 1810645) (lf 1810645))) (node (node (lf 5570224147) (lf 3227973) (lf 7305793448880598712356) (lf 5570224147)) (node (lf 3557187603) (lf 954868679756505152) (lf 3557187603) (lf 3557187603)) (node (lf 1679437) (lf 6641611587432091074604) (lf 1679437) (lf 1679437)) (node (lf 7047258181) (lf 91268592222216) (lf 7047258181) (lf 7047258181))) (node (node (lf 1253401) (lf 3244399) (lf 7969885260326791331908) (lf 1253401)) (node (lf 9076653869361651826838) (lf 6715389541134645952528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912724066449) (lf 8265042163909842763828) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906676941) (lf 7231790286609372577804) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16040960209) (lf 6789140486433576091660) (lf 77978150488493595035746308)) (node (lf 119309428007063) (lf 3441023) (lf 8560262142076933308496) (lf 119309428007063)) (node (lf 12953526453) (lf 8264952072126085890064) (lf 12953526453) (lf 12953526453)) (node (lf 102762089264516544363790356) (lf 7896107289032050409536) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 79791760533807327459983364) (lf 16443449529) (lf 738671711339446292) (lf 79791760533807327459983364)) (node (lf 3825606695) (lf 89620802142238) (lf 3825606695) (lf 3825606695)) (node (lf 106115691389105) (lf 7822239225953552613400) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272279) (lf 936830091722448916) (lf 15101272279) (lf 15101272279))) (node (node (lf 96217938927759) (lf 3440927) (lf 135253084520516) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 900827139401121836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 954875281658249292) (lf 57729796874309) (lf 57729796874309)) (node (lf 53332555800657) (lf 936856480001851419) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 117108525703317) (lf 3244369) (lf 792724802472640550) (lf 117108525703317)) (node (lf 134702591025331) (lf 1008918477656555596) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306960629957) (lf 8265006130714777223212) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1089541) (lf 7986913395) (lf 7969876222341210996748) (lf 1089541)) (node (lf 846763051944411276) (lf 810737552788455440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 7896125277042280857616) (lf 1548443) (lf 1548443)) (node (lf 9003002018649834406084) (lf 8265105231896812109908) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9597722763) (lf 1720445433782452286) (lf 8560027923010472411158) (lf 9597722763)) (node (lf 10920724719606016802824) (lf 105564056289344) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1613893) (lf 783713207050420254) (lf 1613893) (lf 1613893)) (node (lf 761939) (lf 11007123492) (lf 761939) (lf 761939))) (node (node (lf 44531361898505) (lf 3457327) (lf 15570305128) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 954858784151855150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906183) (lf 7084333437505344225310) (lf 128107668906183) (lf 128107668906183)) (node (lf 123709958062288) (lf 1044949473161969744) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 47830836387863) (lf 3391835) (lf 1044926381605847078) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 6715299469142098378768) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14966907023) (lf 7379517380278345973806) (lf 14966907023) (lf 14966907023)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11074117765) (lf 2007283) (lf 135249460641806) (lf 11074117765)) (node (lf 319523) (lf 1008895936393117712) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 6420178589958019465240) (lf 12685058221) (lf 12685058221)) (node (lf 119311441748119) (lf 1107970729612066824) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 112710479093899) (lf 3547567) (lf 135250937036836) (lf 112710479093899)) (node (lf 59926672416781) (lf 123156242333792) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 963864888726962220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1728715) (lf 1048603) (lf 1728715) (lf 1728715))) (node (node (lf 97316510998665) (lf 3473723) (lf 7231916400593078714404) (lf 97316510998665)) (node (lf 97318524526737) (lf 900827140072210486) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262138234951729288) (lf 7896071241543333707806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 100615985488019) (lf 3178857) (lf 7305793459875714990136) (lf 100615985488019)) (node (lf 101717107859607) (lf 963856091828633616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1513254010118275088) (lf 7084369478396991160372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 59930162339885) (lf 8560262102494514708488) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 4765048839) (lf 7986667575) (lf 96766955749396) (lf 4765048839)) (node (lf 1368103) (lf 864774695634100248) (lf 1368103) (lf 1368103)) (node (lf 516127) (lf 6641611576436974796824) (lf 516127) (lf 516127)) (node (lf 48934106603593) (lf 1098963530625744908) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7527046286980976582788) (lf 3408145) (lf 127555160834096) (lf 7527046286980976582788)) (node (lf 130304812884133) (lf 918821190502998046) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503909063) (lf 1008905283047260212) (lf 15503909063) (lf 15503909063)) (node (lf 1810589) (lf 1044926383417786406) (lf 1810589) (lf 1810589))) (node (node (lf 12013723795) (lf 3162439) (lf 9076680879959936892964) (lf 12013723795)) (node (lf 16308936883) (lf 1008911876090232867) (lf 16308936883) (lf 16308936883)) (node (lf 59928551710789) (lf 8264925065921484406828) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549))) (node (node (lf 31337759301641) (lf 3195253) (lf 8560226106682844512324) (lf 31337759301641)) (node (lf 3825655861) (lf 7822194185559232315408) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 7896161325630509187124) (lf 14027399313) (lf 14027399313)) (node (lf 15906480301) (lf 8559955859918876213260) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1335429) (lf 16040730801) (lf 6494001588452941152268) (lf 1335429)) (node (lf 828746454143238280) (lf 107212047671312) (lf 1098997064925085784) (lf 828746454143238280)) (node (lf 516157) (lf 7896026197850478526480) (lf 516157) (lf 516157)) (node (lf 102762974726248130400518164) (lf 8265060184905422045248) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 110511187370117) (lf 135256306548920) (lf 7674728321559367811092) (lf 110511187370117)) (node (lf 7046897703) (lf 94568469520428) (lf 7046897703) (lf 7046897703)) (node (lf 106115624304816) (lf 7822284261949826400280) (lf 106115624304816) (lf 106115624304816)) (node (lf 14564384921) (lf 1107970730417373204) (lf 14564384921) (lf 14564384921))) (node (node (lf 10671480971) (lf 3309861) (lf 127556637229126) (lf 10671480971)) (node (lf 105015240155303) (lf 954870334929666092) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 1008922875233304660) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194929471084095537232) (lf 1044942876092203076) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117108525670533) (lf 3473749) (lf 8707691956389057855526) (lf 117108525670533)) (node (lf 103916265447589) (lf 963886879429279828) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117504253868195217548) (lf 7896125292435443646508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 6912794663) (lf 7969741112153366380552) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 4630585349) (lf 16443662547) (lf 9002947933666353479692) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 864770297789153296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 711654513232298008) (lf 1466539) (lf 1466539)) (node (lf 9003002017000365523092) (lf 698140414741495816) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624270987) (lf 3195139) (lf 972859991474765846) (lf 13624270987)) (node (lf 7181017131) (lf 109961632350275) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115943860034904130) (lf 900806797362266142) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778315) (lf 12349300792) (lf 778315) (lf 778315))) (node (node (lf 44533509398541) (lf 3424565) (lf 15972958318) (lf 44533509398541)) (node (lf 1450033) (lf 864790095440904244) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 8264925058224903012382) (lf 128107132035269) (lf 128107132035269)) (node (lf 942181) (lf 114359612211280) (lf 942181) (lf 942181))) (node (node (lf 47830836371463) (lf 3539291) (lf 9002839867066505691184) (lf 47830836371463)) (node (lf 65424767508503) (lf 7822104113566684741648) (lf 65424767508503) (lf 65424767508503)) (node (lf 999913480043151502) (lf 7379562416274619760686) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15638257865) (lf 7305793433487435923464) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13221798021) (lf 16443662517) (lf 6789140487533087719438) (lf 13221798021)) (node (lf 1466531) (lf 89620667891736) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 7379409281792660979736) (lf 1548461) (lf 1548461)) (node (lf 135804116164807) (lf 10403020812) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 95118293082253) (lf 3260681) (lf 107763280150566) (lf 95118293082253)) (node (lf 90673421184014633310388236) (lf 783715955963707422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 864786796436258862) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525))) (node (node (lf 792713258540826760) (lf 3408193) (lf 792723702961012772) (lf 792713258540826760)) (node (lf 11879702673) (lf 1008906378532118582) (lf 11879702673) (lf 11879702673)) (node (lf 7181279307) (lf 7896107270340352737310) (lf 7181279307) (lf 7181279307)) (node (lf 1892547) (lf 7305577260705321746440) (lf 1892547) (lf 1892547))) (node (node (lf 118208171532423) (lf 3309929) (lf 8560181064089500958776) (lf 118208171532423)) (node (lf 135801968418983) (lf 7084261372214724771856) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027432081) (lf 8264961099116549947444) (lf 14027432081) (lf 14027432081)) (node (lf 1639370194860736556) (lf 972852294893371400) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 13355786375) (lf 16577781975) (lf 114359142055956) (lf 13355786375)) (node (lf 127005875364007) (lf 900803493190197272) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 7822203197156533583896) (lf 12819292335) (lf 12819292335)) (node (lf 48934106505241) (lf 738675560569667598) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 25840603766799) (lf 3178773) (lf 11812208688) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 954870333990141982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 954863187030343734) (lf 1646665) (lf 1646665)) (node (lf 778327) (lf 828759098861748272) (lf 778327) (lf 778327))) (node (node (lf 46732801122323) (lf 3293511) (lf 891802894763343908) (lf 46732801122323)) (node (lf 1482805) (lf 918844288233209928) (lf 1482805) (lf 1482805)) (node (lf 44535388872717) (lf 7527082324569524437036) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 134149546344456) (lf 15638241477) (lf 15638241477))) (node (node (lf 48929945329673) (lf 3162487) (lf 8707836088069808390212) (lf 48929945329673)) (node (lf 3825655833) (lf 6715398548333900709904) (lf 3825655833) (lf 3825655833)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 96766418878476) (lf 1957999) (lf 1957999)))))) (node (node (node (node (node (lf 90117) (lf 16040943791) (lf 127552744914956) (lf 90117)) (node (lf 10330573028832560988168) (lf 3449251) (lf 936857582734803014) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 7895990169053459496976) (lf 106115288719541) (lf 106115288719541)) (node (lf 8929188018558074372242) (lf 7822338321638029361206) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 13355901063) (lf 16577896665) (lf 6125057704176870785044) (lf 13355901063)) (node (lf 1035923583015338118) (lf 954846689523949592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 70922862534705) (lf 7379508360984463310872) (lf 70922862534705) (lf 70922862534705)) (node (lf 12691792317210438565960) (lf 1098963530759962638) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 9961448981879765196806) (lf 3375385) (lf 135252279214136) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 810742501865848876) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852103) (lf 954868684588482624) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321375) (lf 1071953478740197424) (lf 15101321375) (lf 15101321375))) (node (node (lf 86321931657363) (lf 3375437) (lf 9076843009546522525732) (lf 86321931657363)) (node (lf 64324987297813) (lf 963880284506996808) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827885064449117683724) (lf 7527091331768779194412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1597575) (lf 130857723298000) (lf 8560081960708442816524) (lf 1597575)) (node (lf 253979) (lf 85771571191824) (lf 253979) (lf 253979)) (node (lf 516123) (lf 7896071233846752313360) (lf 516123) (lf 516123)) (node (lf 121510599237781) (lf 7896125307828606435400) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 900803497552822404) (lf 16376496348) (lf 101165136543766) (lf 900803497552822404)) (node (lf 3825508361) (lf 98966986522676) (lf 3825508361) (lf 3825508361)) (node (lf 581699) (lf 8265042148516679974936) (lf 581699) (lf 581699)) (node (lf 119311307448473) (lf 792718756635082774) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11745353871) (lf 3424553) (lf 135253889826896) (lf 11745353871)) (node (lf 96218744414351) (lf 810743601377476654) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135164195684672269221896) (lf 7084324430306089467934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 12987084341976316444752) (lf 107760730013723) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 891803994274971686) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 1008923970718318659) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027415751) (lf 7084360467899201519662) (lf 14027415751) (lf 14027415751)) (node (lf 16577847527) (lf 7305703361494888349704) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 4630683653) (lf 2007157) (lf 666610818766503950) (lf 4630683653)) (node (lf 105014031999119) (lf 918841536031588368) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 864776900563173400) (lf 4362575925) (lf 4362575925)) (node (lf 65426915254295) (lf 828747552714588168) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 42334217674757) (lf 3293443) (lf 108862657576996) (lf 42334217674757)) (node (lf 15772016811) (lf 116558702215203) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 783720903631814700) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827037) (lf 13959913552) (lf 1827037) (lf 1827037))) (node (node (lf 10035389090457605734408) (lf 3408183) (lf 6789149506826970382372) (lf 10035389090457605734408)) (node (lf 3288719377) (lf 954862087988478004) (lf 3288719377) (lf 3288719377)) (node (lf 128107668971721) (lf 7084369466302363254814) (lf 128107668971721) (lf 128107668971721)) (node (lf 942187) (lf 1108013062084804712) (lf 942187) (lf 942187))) (node (node (lf 118207768879251) (lf 3473761) (lf 7969930285327948841008) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 783712106733486096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 7527172397661583638574) (lf 1712209) (lf 1712209)) (node (lf 7449960523) (lf 7674737322161552801800) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 2617319431) (lf 16443416757) (lf 747675612059320334) (lf 2617319431)) (node (lf 55528894341157) (lf 774702703288090648) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 6420241640352802766872) (lf 4362592287) (lf 4362592287)) (node (lf 8191327264458147414166) (lf 882790748511567884) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 112711552835717) (lf 3244301) (lf 135251071254566) (lf 112711552835717)) (node (lf 130303739125925) (lf 819744752982736926) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 1008901984512376878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1843421) (lf 1107975678689460260) (lf 1843421) (lf 1843421))) (node (node (lf 1204243) (lf 3547567) (lf 8781478931584518651940) (lf 1204243)) (node (lf 864788446912544912) (lf 918839882200670272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1925323) (lf 7896161313535881281566) (lf 1925323) (lf 1925323)) (node (lf 8929278100447367282850) (lf 666607520231620616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7896026202252887867526) (lf 3342701) (lf 8707908139066776682552) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8264852992934283558928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206673) (lf 8265006135112823734324) (lf 15101206673) (lf 15101206673)) (node (lf 15906726093) (lf 78074720927756) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 548871) (lf 16040943791) (lf 9396289548) (lf 548871)) (node (lf 119307280507029) (lf 3359103) (lf 1062958372301406278) (lf 119307280507029)) (node (lf 12953526455) (lf 7379508356586416799760) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610133) (lf 8265105215404137693238) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 40133852274697) (lf 16577667257) (lf 8707601874500905631764) (lf 40133852274697)) (node (lf 3825524773) (lf 1008895936929988632) (lf 3825524773) (lf 3825524773)) (node (lf 11806492703664705601584) (lf 8264952076524132401176) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 119311441764553) (lf 747682760227078164) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 87420906365063) (lf 3522841) (lf 118760409858116) (lf 87420906365063)) (node (lf 61026049810447) (lf 864785690951942188) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933166964745) (lf 954873082634993736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297))) (node (node (lf 117110136283283) (lf 3490125) (lf 7674638259462424887334) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 954875284275494988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323589) (lf 7527136367765052981292) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1335443) (lf 130857454665904) (lf 828739305840508940) (lf 1335443)) (node (lf 1269899) (lf 774698305241579536) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 7896107262643771342864) (lf 1564861) (lf 1564861)) (node (lf 134705007206597) (lf 7896161338824648720460) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 1006739467) (lf 134156258083004) (lf 135249997512726) (lf 1006739467)) (node (lf 7046897713) (lf 100066027659318) (lf 7046897713) (lf 7046897713)) (node (lf 1630403) (lf 7896161310237346398232) (lf 1630403) (lf 1630403)) (node (lf 14564270233) (lf 1098963531296833558) (lf 14564270233) (lf 14564270233))) (node (node (lf 26939175854093) (lf 3457325) (lf 14496563288) (lf 26939175854093)) (node (lf 131403384938639) (lf 900827139535339566) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 7895981169550786134046) (lf 110514274869385) (lf 110514274869385)) (node (lf 1013431976714764496) (lf 1044943975603830854) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 17044108140563) (lf 3277145) (lf 8560262118987189125158) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 6346364587667236257808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027382927) (lf 7896017207143898185774) (lf 14027382927) (lf 14027382927)) (node (lf 16577781927) (lf 792708309798223880) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11074084997) (lf 1675403390463148084) (lf 101164599672846) (lf 11074084997)) (node (lf 999903581552459918) (lf 963849490866135056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 963856092365504536) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038939215151126) (lf 1044920334828765192) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 95117487743115) (lf 3449251) (lf 129753378816036) (lf 95117487743115)) (node (lf 26941055131685) (lf 117658213859395) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 900814493943660588) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827027) (lf 15838961772) (lf 1827027) (lf 1827027))) (node (node (lf 97316511015049) (lf 3359035) (lf 8707610890496253411364) (lf 97316511015049)) (node (lf 35737416605713) (lf 1008905279020490804) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443769540) (lf 7379562407478526738462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581))) (node (node (lf 100615582834823) (lf 3195235) (lf 972874285125926960) (lf 100615582834823)) (node (lf 101717107957927) (lf 900805697045331984) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750363153) (lf 7896125293534955274286) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469458493610) (lf 7969930263337716285448) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 4764852231) (lf 2023543) (lf 82473304375316) (lf 4764852231)) (node (lf 1026915284114751620) (lf 810737553325326360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516151) (lf 7822194189957278826520) (lf 516151) (lf 516151)) (node (lf 9076798001593970114710) (lf 972854491231772684) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7527046280383705464964) (lf 3244303) (lf 108863462883376) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 900806791724818462) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 918833290499686452) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832803997) (lf 882796796832153638) (lf 14832803997) (lf 14832803997))) (node (node (lf 10134659219) (lf 3260741) (lf 7969876235535350530084) (lf 10134659219)) (node (lf 7717953587) (lf 954870336271843392) (lf 7717953587) (lf 7717953587)) (node (lf 44535388921925) (lf 7084333445201925619756) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047258149) (lf 96766150443016) (lf 7047258149) (lf 7047258149))) (node (node (lf 13745439023113) (lf 3285391) (lf 8560181070686570725444) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7084324422609508073488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206733) (lf 7822338320538517733428) (lf 15101206733) (lf 15101206733)) (node (lf 15906676909) (lf 7305577262904345001996) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1106053) (lf 16040960177) (lf 7231862344203410636812) (lf 1106053)) (node (lf 101715094446217) (lf 3473791) (lf 972891877311971408) (lf 101715094446217)) (node (lf 12416622745) (lf 7084369458605781860368) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 84122371432583) (lf 15638143161) (lf 747678910594203668) (lf 84122371432583)) (node (lf 3288653833) (lf 86871888125982) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 8264961083723387158552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709622509721) (lf 972862741596012564) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10671497359) (lf 3473695) (lf 13154385988) (lf 10671497359)) (node (lf 91277957943850287122169870) (lf 918828892922937388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 963882480913006668) (lf 44535120437257) (lf 44535120437257)) (node (lf 70925010313305) (lf 936856485035114564) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 99516071190661) (lf 3375445) (lf 7231952430489609371686) (lf 99516071190661)) (node (lf 99517816152213) (lf 1008918473160097859) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886822541) (lf 7527172396562072010796) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986864231) (lf 7231871349203642138632) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 872488965) (lf 7986896979) (lf 7969885229540465754124) (lf 872488965)) (node (lf 990878240020267148) (lf 810727102260609040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 7896161305839299887120) (lf 1564851) (lf 1564851)) (node (lf 8117540287063797563540) (lf 698134917183275016) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 11476770955) (lf 1720439936224313406) (lf 7674593214670058078230) (lf 11476770955)) (node (lf 1400875) (lf 105563585798208) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 810734804814692382) (lf 46734412161093) (lf 46734412161093)) (node (lf 761931) (lf 11140382747) (lf 761931) (lf 761931))) (node (node (lf 44533509398543) (lf 3506479) (lf 135255768875116) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 954870335063883822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 123709823844560) (lf 1071971070926241872) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 47832447000599) (lf 3440987) (lf 7231952435987167510576) (lf 47832447000599)) (node (lf 1499191) (lf 7084234350616960499728) (lf 1499191) (lf 1499191)) (node (lf 16040648847) (lf 7527091332868290822190) (lf 16040648847) (lf 16040648847)) (node (lf 1621353597059760200) (lf 7969822176946659196936) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 13221601413) (lf 16443662549) (lf 9530507278) (lf 13221601413)) (node (lf 1351843) (lf 1008885487811190800) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 6641539518842936737816) (lf 12685058205) (lf 12685058205)) (node (lf 122610110881991) (lf 85221279006728) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 86321394720901) (lf 3178761) (lf 11006902308) (lf 86321394720901)) (node (lf 59926403915789) (lf 123155772080195) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 1008900885000749100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728667) (lf 1269888) (lf 1728667) (lf 1728667))) (node (node (lf 114908697043081) (lf 3506491) (lf 7969786163542802956324) (lf 114908697043081)) (node (lf 11879702701) (lf 954863182198366262) (lf 11879702701) (lf 11879702701)) (node (lf 8560262142083443769480) (lf 8265006123018195828766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876131) (lf 6051198663690790535176) (lf 1876131) (lf 1876131))) (node (node (lf 118208171532435) (lf 3211625) (lf 7969876246530466807864) (lf 118208171532435)) (node (lf 135802102669479) (lf 1008892088102420496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1513262256791027728) (lf 7527091336166825705524) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1639370194860933196) (lf 8707836055084459556872) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 9597689991) (lf 13798700558169410289718) (lf 101165002326036) (lf 9597689991)) (node (lf 3691372583) (lf 864780748853870616) (lf 3691372583) (lf 3691372583)) (node (lf 12953575607) (lf 7084333434206809341976) (lf 12953575607) (lf 12953575607)) (node (lf 48934106603545) (lf 1107970729880502284) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1171471) (lf 3457297) (lf 129754184122416) (lf 1171471)) (node (lf 130303739076749) (lf 918841536971112478) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036103) (lf 864791194482769974) (lf 14430036103) (lf 14430036103)) (node (lf 6510338135) (lf 1071947981182058534) (lf 6510338135) (lf 6510338135))) (node (node (lf 14161207443) (lf 3211591) (lf 882795695508586532) (lf 14161207443)) (node (lf 12282388627) (lf 1008911880586788928) (lf 12282388627) (lf 12282388627)) (node (lf 42336231399437) (lf 6715425585324827770924) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517))) (node (node (lf 48929945346057) (lf 3228021) (lf 8781587035567761784900) (lf 48929945346057)) (node (lf 31339772813337) (lf 7895981161854204739600) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101206673) (lf 8265096207105371308084) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 82472767504396) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1597573) (lf 15906709713) (lf 747674512547692556) (lf 1597573)) (node (lf 972861642219094152) (lf 117660831105059) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 8264961079325340647440) (lf 499755) (lf 499755)) (node (lf 119311307530437) (lf 7896161332227578953792) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 110511187435657) (lf 1108019664322756792) (lf 936830094944108564) (lf 110511187435657)) (node (lf 7046750217) (lf 107213927710764) (lf 7046750217) (lf 7046750217)) (node (lf 106115624272048) (lf 7896071238244798824472) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622493385) (lf 10066550806) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 11745222795) (lf 3326245) (lf 135253218738246) (lf 11745222795)) (node (lf 97318524477583) (lf 963864889196724268) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333810761) (lf 1008923974744932438) (lf 57730333810761) (lf 57730333810761)) (node (lf 12986944728738600517712) (lf 1071964473856475204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 117110136348821) (lf 3490133) (lf 828753599491670054) (lf 117110136348821)) (node (lf 103916265447573) (lf 963886874261880899) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707800064226900869260) (lf 8265060173910305767468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1409392645) (lf 16443662515) (lf 936825696897597452) (lf 1409392645)) (node (lf 1302559) (lf 900809545336029200) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 774704908015599640) (lf 1466523) (lf 1466523)) (node (lf 9003002018649834291348) (lf 10402988040) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 109964250284104) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 918821195871780894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 680011) (lf 13153894427) (lf 680011) (lf 680011))) (node (node (lf 44533509398537) (lf 3473717) (lf 135256305746036) (lf 44533509398537)) (node (lf 3288719405) (lf 864790088998453300) (lf 3288719405) (lf 3288719405)) (node (lf 114912455598217) (lf 7084360459103108497438) (lf 114912455598217) (lf 114912455598217)) (node (lf 827459) (lf 1044953871208480856) (lf 827459) (lf 827459))) (node (node (lf 47832447049751) (lf 3318163) (lf 7674728336952530599984) (lf 47832447049751)) (node (lf 65424633258007) (lf 7895891089861657165840) (lf 65424633258007) (lf 65424633258007)) (node (lf 1071971074081079438) (lf 7527136368864564609070) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1908965) (lf 7674728314962298044424) (lf 1908965) (lf 1908965)))) (node (node (node (lf 7231862348606289805445) (lf 2007269) (lf 7231862345302922264590) (lf 7231862348606289805445)) (node (lf 1351717) (lf 85772108062744) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 7526983234382605828120) (lf 1548445) (lf 1548445)) (node (lf 118211661586583) (lf 738667307118845964) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479126669) (lf 3293449) (lf 114360350015526) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 878297595452440606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736550504451858498) (lf 900815593455288366) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749))) (node (node (lf 936828446616682632) (lf 3440961) (lf 7231952429390097743908) (lf 936828446616682632)) (node (lf 106114751766673) (lf 900825489529700416) (lf 106114751766673) (lf 106114751766673)) (node (lf 5167996939) (lf 8265042151815214858270) (lf 5167996939) (lf 5167996939)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515))) (node (node (lf 118209782210711) (lf 3195245) (lf 7969930289725995352120) (lf 118209782210711)) (node (lf 105015642742935) (lf 7379409277394614468624) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 7379562419573154644020) (lf 15101206729) (lf 15101206729)) (node (lf 1639370194458083372) (lf 1044909888931430408) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 10134610055) (lf 16577781943) (lf 130851816718356) (lf 10134610055)) (node (lf 127005338427527) (lf 900827138058944536) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 7895990173451506008088) (lf 12819292319) (lf 12819292319)) (node (lf 53332287332425) (lf 792718756098211854) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 25840603750411) (lf 3227925) (lf 107764488110136) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 963857187447791646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 963870386285101110) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 882802294390292528) (lf 6376054815) (lf 6376054815))) (node (node (lf 46732801155093) (lf 3342663) (lf 8560262117887677497380) (lf 46732801155093)) (node (lf 64324987412501) (lf 954873083104755784) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928820162573) (lf 7822230229749414133804) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 135249057988616) (lf 15638241445) (lf 15638241445))) (node (node (lf 48932092846101) (lf 3211639) (lf 8781623064364780814404) (lf 48932092846101)) (node (lf 4362543157) (lf 7084333429808762830864) (lf 4362543157) (lf 4362543157)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 101164465455116) (lf 7449960495) (lf 7449960495)))))) (node (node (node (node (node (lf 155653) (lf 1958119) (lf 129751768203276) (lf 155653)) (node (lf 10330573028832560971784) (lf 3187075) (lf 8560262136579375169606) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 8264925050528321617936) (lf 101717107974297) (lf 101717107974297)) (node (lf 1744981) (lf 7896125297933001785398) (lf 1744981) (lf 1744981))) (node (node (lf 13356032135) (lf 16577896633) (lf 6493992585651732906004) (lf 13356032135)) (node (lf 1035927981061849222) (lf 954870333587488792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 7527082313574408159256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12691760790363645214744) (lf 698140415546802196) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 87420906365067) (lf 3408153) (lf 12349079608) (lf 87420906365067)) (node (lf 61026184060967) (lf 819749701120606252) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 963875883843240000) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827031) (lf 1098975076504469552) (lf 1827031) (lf 1827031))) (node (node (lf 99516071190675) (lf 3391821) (lf 1044925282094219300) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 1008916278633300040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1204363) (lf 130857723297968) (lf 792710508821479436) (lf 1204363)) (node (lf 1286299) (lf 107212853870608) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 8265006115321614434320) (lf 417835) (lf 417835)) (node (lf 134704738771141) (lf 8265060189303468556360) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 900803498022609030) (lf 16376496316) (lf 108861718052886) (lf 900803498022609030)) (node (lf 7046897701) (lf 98966516031540) (lf 7046897701) (lf 7046897701)) (node (lf 614467) (lf 7822338305145354944536) (lf 614467) (lf 614467)) (node (lf 14564368537) (lf 882790749182656534) (lf 14564368537) (lf 14564368537))) (node (node (lf 6420178585566483398790) (lf 3375405) (lf 13959692368) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 819750800632234030) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135754527527676485861384) (lf 7379472335485979164702) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 123710025179345) (lf 107762542444612) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 7969930279830390702118) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 1008923977362178134) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027415695) (lf 7379508373079091216430) (lf 14027415695) (lf 14027415695)) (node (lf 16040911047) (lf 7674638242969750470664) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 4630814725) (lf 64329148440629) (lf 90169483231246) (lf 4630814725)) (node (lf 855771350710796430) (lf 954852740864573456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 900805697582202904) (lf 4362575917) (lf 4362575917)) (node (lf 65426780905495) (lf 882790748243132424) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 114360215797796) (lf 9887797105876965343236)) (node (lf 15771984011) (lf 116558702215235) (lf 15771984011) (lf 15771984011)) (node (lf 125908377215173) (lf 810742501396086828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810643) (lf 14496235547) (lf 1810643) (lf 1810643))) (node (node (lf 79724190736521) (lf 3424567) (lf 7231871364596804927524) (lf 79724190736521)) (node (lf 35737416622097) (lf 954862082686738484) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311039013001) (lf 7379517371482252951582) (lf 119311039013001) (lf 119311039013001)) (node (lf 876611) (lf 5460866824533992112136) (lf 876611) (lf 876611))) (node (node (lf 87421443301511) (lf 3490145) (lf 936845488106897456) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 810733704497758224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 7822320302841473335342) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4764803079) (lf 16443547861) (lf 6789194530728616263694) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 783709901133471768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 6641602569237720039448) (lf 532543) (lf 532543)) (node (lf 9076798002144061571222) (lf 891797947766325260) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 112711552966797) (lf 3293453) (lf 11141120038) (lf 112711552966797)) (node (lf 130303739125901) (lf 878301993499017246) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430052551) (lf 819754098697355316) (lf 14430052551) (lf 14430052551)) (node (lf 15101304989) (lf 90170356400164) (lf 15101304989) (lf 15101304989))) (node (node (lf 1543675923) (lf 3178821) (lf 9076626836764408348708) (lf 1543675923)) (node (lf 1466419) (lf 918841539252813888) (lf 1466419) (lf 1466419)) (node (lf 1663115) (lf 8265096195010743402526) (lf 1663115) (lf 1663115)) (node (lf 7315726437) (lf 82472499068936) (lf 7315726437) (lf 7315726437))) (node (node (lf 7896026205551489900678) (lf 3162479) (lf 1044936277210497080) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 6420241635954756255760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712273) (lf 7822320306140008218676) (lf 1712273) (lf 1712273)) (node (lf 15906726061) (lf 81373255860236) (lf 15906726061) (lf 15906726061))))) (node (node (node (node (lf 155659) (lf 16040911023) (lf 6125057699778824273932) (lf 155659)) (node (lf 101715094462601) (lf 3383707) (lf 1071965571556163654) (lf 101715094462601)) (node (lf 12416639129) (lf 7527082309176361648144) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 7527172407557188288576) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 4899086345) (lf 16443580633) (lf 9002749779680795328532) (lf 4899086345)) (node (lf 2617548809) (lf 1008889885857701912) (lf 2617548809) (lf 2617548809)) (node (lf 11806492703664705568816) (lf 7084369463003828371480) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 14564384981) (lf 792718756500865044) (lf 14564384981) (lf 14564384981))) (node (node (lf 96216999387271) (lf 3359007) (lf 127556503011396) (lf 96216999387271)) (node (lf 61026049777679) (lf 878307491996762156) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 963880281889751112) (lf 57729259986953) (lf 57729259986953)) (node (lf 53332690018385) (lf 1107986673805738040) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321931657349) (lf 3178833) (lf 7969786164642314584102) (lf 86321931657349)) (node (lf 101716973740197) (lf 963882476215304259) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724033677) (lf 7822284272944942678060) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986815079) (lf 738665114269679624) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 1597587) (lf 129757943038128) (lf 7305793435686459179020) (lf 1597587)) (node (lf 103914386137229) (lf 783705504496336912) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 8265042144118633463824) (lf 1548467) (lf 1548467)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 2885804043) (lf 8658018415) (lf 10067378198) (lf 2885804043)) (node (lf 7046832137) (lf 107214598799414) (lf 7046832137) (lf 7046832137)) (node (lf 1663171) (lf 8265105198911463276568) (lf 1663171) (lf 1663171)) (node (lf 8265118743802991411352) (lf 1107970730551590934) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 44531361898509) (lf 3506477) (lf 130857453863016) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 918829992434565166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 8264916051025648255006) (lf 128107132035271) (lf 128107132035271)) (node (lf 123709958095064) (lf 108860241657883) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 47830433718291) (lf 3342681) (lf 972868787567788070) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 6420151563962208682000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730767) (lf 8264952088618760306734) (lf 16040730767) (lf 16040730767)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13221568645) (lf 13724904574675183108148) (lf 114358739402766) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 963849490866397200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 1008892088639291416) (lf 12953559197) (lf 12953559197)) (node (lf 103367511432038939215052822) (lf 1071941932593037320) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 112709673787531) (lf 3482023) (lf 130852890460196) (lf 112709673787531)) (node (lf 26941055082509) (lf 117660831678550) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377182341) (lf 918828892453175340) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019))) (node (node (lf 114908697059465) (lf 3391803) (lf 747687706687225892) (lf 114908697059465)) (node (lf 4362477585) (lf 1008913530995081268) (lf 4362477585) (lf 4362477585)) (node (lf 7969930299079227113608) (lf 7527136360068471586846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 630578723212591112) (lf 1925349) (lf 1925349))) (node (node (lf 118207768879239) (lf 3309923) (lf 1071953476928258096) (lf 118207768879239)) (node (lf 101717107957911) (lf 918820095554846736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1513262256791060552) (lf 8265060175009817395246) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617434119) (lf 7986896983) (lf 7674521155976508391444) (lf 2617434119)) (node (lf 1026919682161262724) (lf 810731500307120152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 7895981166252251250712) (lf 4228243487) (lf 4228243487)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753))) (node (node (lf 7527046286980976582794) (lf 3326223) (lf 114361021104176) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 900806791725080606) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 954862087518715956) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810637) (lf 891803996086911014) (lf 1810637) (lf 1810637))) (node (node (lf 12013707411) (lf 3293509) (lf 8560172045895129923620) (lf 12013707411)) (node (lf 12282405043) (lf 963875879145463872) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162635) (lf 7527055302971760164908) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852630117) (lf 101164197019656) (lf 7852630117) (lf 7852630117))) (node (node (lf 31337759301653) (lf 3342703) (lf 891820486949388356) (lf 31337759301653)) (node (lf 1515577) (lf 7379472327789397770256) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 7896125296833490157620) (lf 14027432081) (lf 14027432081)) (node (lf 1941709) (lf 7674512144379207122956) (lf 1941709) (lf 1941709))))) (node (node (node (node (lf 1138821) (lf 16040927441) (lf 7969732107153134878732) (lf 1138821)) (node (lf 119307280490633) (lf 3506559) (lf 8707908156658962727000) (lf 119307280490633)) (node (lf 12953526425) (lf 7527091316375616405520) (lf 12953526425) (lf 12953526425)) (node (lf 102762974708232082422267924) (lf 7822338327135587500096) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 110511187370119) (lf 135256306680024) (lf 6789194534027151147028) (lf 110511187370119)) (node (lf 7046832167) (lf 107212988186654) (lf 7046832167) (lf 7046832167)) (node (lf 869299194305118384) (lf 7379562404179991855128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14564384969) (lf 1044920335634071572) (lf 14564384969) (lf 14564384969))) (node (node (lf 11745239183) (lf 3490079) (lf 114362497499206) (lf 11745239183)) (node (lf 97318524510375) (lf 918841537910636588) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 1008918477186793548) (lf 57730333745221) (lf 57730333745221)) (node (lf 70925010313297) (lf 972885277557686299) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 117108257235077) (lf 3391829) (lf 7674674288259443916838) (lf 117108257235077)) (node (lf 134702322573477) (lf 1008918479804039244) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306960629901) (lf 7896107278036934131756) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927751) (lf 7305658325498614562824) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1409359877) (lf 7986896947) (lf 891789700623810572) (lf 1409359877)) (node (lf 990895282651873428) (lf 819734301515366416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 8265096187314162008080) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 13624254603) (lf 8657838145) (lf 9076545764274534137878) (lf 13624254603)) (node (lf 3154485291) (lf 107215269888064) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 819742004069449758) (lf 55531042086981) (lf 55531042086981)) (node (lf 761883) (lf 11141341222) (lf 761883) (lf 761883))) (node (node (lf 26939175837705) (lf 3375413) (lf 15838740588) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 819754099167117364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 7527055295275178770462) (lf 128106595147913) (lf 128106595147913)) (node (lf 843877) (lf 1107999867945271376) (lf 843877) (lf 843877))) (node (node (lf 30238650327059) (lf 3473755) (lf 7969822198936891752496) (lf 30238650327059)) (node (lf 31339772796967) (lf 7379382255796850196496) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040845455) (lf 7822239238048180518958) (lf 16040845455) (lf 16040845455)) (node (lf 1908967) (lf 8560117987306438590472) (lf 1908967) (lf 1908967)))) (node (node (node (lf 11074183301) (lf 16443662517) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 1368227) (lf 1008913528579162128) (lf 1368227) (lf 1368227)) (node (lf 1548469) (lf 6715326495137909162008) (lf 1548469) (lf 1548469)) (node (lf 135804250415303) (lf 666609712476880908) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95117487743109) (lf 3211529) (lf 96768163708966) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 123158389817440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670170696942895236) (lf 810743600907714606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131))) (node (node (lf 114910844559501) (lf 3350935) (lf 8560081973902582349860) (lf 114910844559501)) (node (lf 106114751783057) (lf 954870335600754742) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262142083443753096) (lf 7527172388865490616350) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925351) (lf 6789068426640514777096) (lf 1925351) (lf 1925351))) (node (node (lf 118209782145171) (lf 3228009) (lf 8560172056890246201400) (lf 118209782145171)) (node (lf 135802102669463) (lf 6346391609265000529936) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432137) (lf 7822239241346715402292) (lf 14027432137) (lf 14027432137)) (node (lf 1639370194860933164) (lf 8781623031379431981064) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 10134560903) (lf 16577880279) (lf 107762072190996) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 864774695835664408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7379481339386699038744) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348809) (lf 698139315632504846) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 17043571204107) (lf 3490065) (lf 134152230699056) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 954852741804097566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503777927) (lf 900819991501799478) (lf 15503777927) (lf 15503777927)) (node (lf 794719) (lf 1107976778201088038) (lf 794719) (lf 794719))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7969885242734605287460) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 1008911876090257472) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710733) (lf 7084360466799689891884) (lf 59928551710733) (lf 59928551710733)) (node (lf 6778560549) (lf 118756383326216) (lf 6778560549) (lf 6778560549))) (node (node (lf 48932092846103) (lf 3277173) (lf 936856483223175236) (lf 48932092846103)) (node (lf 4362543159) (lf 8264916043329066860560) (lf 4362543159) (lf 4362543159)) (node (lf 1728595) (lf 8265105214304626065460) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 90169349013516) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1138823) (lf 15906709681) (lf 6789194529629104635916) (lf 1138823)) (node (lf 972878684850667668) (lf 734170311808974864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499739) (lf 7379562399781945344016) (lf 499739) (lf 499739)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 684626317392527492) (lf 135255501242552) (lf 972858891963138068) (lf 684626317392527492)) (node (lf 3825606693) (lf 95668451639342) (lf 3825606693) (lf 3825606693)) (node (lf 106115490054320) (lf 8265006119719660945432) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101272277) (lf 10403102742) (lf 15101272277) (lf 15101272277))) (node (node (lf 96217938911367) (lf 3211559) (lf 13288603718) (lf 96217938911367)) (node (lf 131403519221927) (lf 963864884029186092) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852041) (lf 6420241643651337650206) (lf 48933703852041) (lf 48933703852041)) (node (lf 12987084341976450695256) (lf 1098986071620747332) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 7674728331454972461094) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 963886881576763476) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132620) (lf 8265096202707324796972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577798375) (lf 747672313524437000) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 2483134469) (lf 16577880275) (lf 8560262104693537964044) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 900799095143686160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 783712107270357016) (lf 1400987) (lf 1400987)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367))) (node (node (lf 1155085) (lf 3227907) (lf 96768029491236) (lf 1155085)) (node (lf 11611234443) (lf 112161126056012) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 954849992890810398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 679963) (lf 13154607172) (lf 679963) (lf 679963))) (node (node (lf 82209907429028706310520840) (lf 3506485) (lf 16375611508) (lf 82209907429028706310520840)) (node (lf 35737416622125) (lf 878307492533633076) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906181) (lf 7527082316872943042590) (lf 128107668906181) (lf 128107668906181)) (node (lf 942183) (lf 1098997066737025112) (lf 942183) (lf 942183))) (node (node (lf 84023517546404981246148614) (lf 3375457) (lf 7969876242132420296752) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8264825971336519286800) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065159822) (lf 7822284274044454305838) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15638241481) (lf 7969876220142187741192) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1105927) (lf 2007253) (lf 7305649321597894688782) (lf 1105927)) (node (lf 3557138469) (lf 107212853936152) (lf 3557138469) (lf 3557138469)) (node (lf 1564735) (lf 7822131139562495524888) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 738675560435449868) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552868493) (lf 3326217) (lf 118758396592166) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 810737553727979550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027664485213765386246) (lf 918829991964803118) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741))) (node (node (lf 936845489248256140) (lf 3473729) (lf 7969822192339821985828) (lf 936845489248256140)) (node (lf 12953460909) (lf 900825483422752832) (lf 12953460909) (lf 12953460909)) (node (lf 12175328511995280900106) (lf 7822338308443889827870) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1990891) (lf 7969660047360073564168) (lf 1990891) (lf 1990891))) (node (node (lf 6715326495144419672198) (lf 3244397) (lf 8560226100085774745656) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 7526983229984559317008) (lf 135802505322663) (lf 135802505322663)) (node (lf 1712329) (lf 7527136372163099492404) (lf 1712329) (lf 1712329)) (node (lf 1941739) (lf 1062924287440945160) (lf 1941739) (lf 1941739)))) (node (node (node (lf 11208351879) (lf 16577650871) (lf 134150351650836) (lf 11208351879)) (node (lf 127005875298439) (lf 918817891968114712) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819226783) (lf 8264925054926368129048) (lf 12819226783) (lf 12819226783)) (node (lf 53332287332377) (lf 882790748645785614) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 25840603750407) (lf 3277077) (lf 108863999754296) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 963877533244899358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 1008906382558887990) (lf 48933166964805) (lf 48933166964805)) (node (lf 778271) (lf 891809493645049904) (lf 778271) (lf 778271))) (node (node (lf 46732801122309) (lf 3424585) (lf 972867688056160292) (lf 46732801122309)) (node (lf 31339638464533) (lf 954873077803057219) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928551661581) (lf 7896017206044386557996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 9127854088) (lf 16443613413) (lf 16443613413))) (node (node (lf 48932092846089) (lf 3252619) (lf 972885280242204740) (lf 48932092846089)) (node (lf 35737953542169) (lf 7379481334988652527632) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295916691) (lf 7896071254737473241142) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727)))))) (node (node (node (node (node (lf 548869) (lf 16040911023) (lf 130851279847436) (lf 548869)) (node (lf 84122774184073) (lf 3219847) (lf 8707836089169320017990) (lf 84122774184073)) (node (lf 12416639157) (lf 6715425569931664982032) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610181) (lf 8265060179407863906358) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 1122313) (lf 16577798361) (lf 6789140490831622602772) (lf 1122313)) (node (lf 8486322024707295297670) (lf 963853888912646168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 7822230218754297856024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12691792317210438467608) (lf 10403086356) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 96216999387275) (lf 3424537) (lf 108864805060676) (lf 96216999387275)) (node (lf 61026184060943) (lf 864785690750451747) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 1008911880117026880) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967038111) (lf 1107982275759226928) (lf 14967038111) (lf 14967038111))) (node (node (lf 117108257235091) (lf 3440973) (lf 9003074047650059616292) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 1008916280780783688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939107644646129676) (lf 8264961094718503436332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 1335435) (lf 1071986469257216176) (lf 8560117989505461846028) (lf 1335435)) (node (lf 1302683) (lf 878288798419763216) (lf 1302683) (lf 1302683)) (node (lf 417819) (lf 7527172381168909221904) (lf 417819) (lf 417819)) (node (lf 119311307415701) (lf 7896161336625625464904) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 900803498022609028) (lf 16376365244) (lf 118757322850326) (lf 900803498022609028)) (node (lf 7046733833) (lf 107214464581684) (lf 7046733833) (lf 7046733833)) (node (lf 680003) (lf 7896125281440327368728) (lf 680003) (lf 680003)) (node (lf 15101272265) (lf 972862741730230294) (lf 15101272265) (lf 15101272265))) (node (node (lf 1187857) (lf 3391789) (lf 127557845188696) (lf 1187857)) (node (lf 105015105872015) (lf 864786796906020910) (lf 105015105872015) (lf 105015105872015)) (node (lf 119310502125765) (lf 7527046288075924013086) (lf 119310502125765) (lf 119310502125765)) (node (lf 123709890961617) (lf 936857579513495579) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 8560226090190170095654) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 702645114417381392) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966988999) (lf 7527082325669036064814) (lf 14966988999) (lf 14966988999)) (node (lf 16040911015) (lf 7969786148149640167432) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 9463472261) (lf 64328208916533) (lf 91268994875406) (lf 9463472261)) (node (lf 999886538786652302) (lf 954842291477438480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 918820096091717656) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151174) (lf 936833943771676680) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 81000834017446539126980612) (lf 3326211) (lf 118758262374436) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 116561320050772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 819749700650844204) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810635) (lf 14496784472) (lf 1810635) (lf 1810635))) (node (node (lf 97316511015053) (lf 3506487) (lf 7969741127546529169444) (lf 97316511015053)) (node (lf 4362477613) (lf 954870335466537012) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035209) (lf 7527091324072197799966) (lf 128107132035209) (lf 128107132035209)) (node (lf 942147) (lf 76974940848136) (lf 942147) (lf 942147))) (node (node (lf 100615985504407) (lf 3514795) (lf 8560262124484747264048) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 819740903752515600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535388905489) (lf 7896107279136445759534) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1543626759) (lf 16443547829) (lf 792711608333107214) (lf 1543626759)) (node (lf 810742502000967812) (lf 783715955561054232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 7084324427007554584600) (lf 4228309039) (lf 4228309039)) (node (lf 9076770979996205891734) (lf 936825693675937804) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 6346382602072256233604) (lf 3162383) (lf 101166881374256) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 864777994370547742) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 864790094971142196) (lf 15503794375) (lf 15503794375)) (node (lf 14832804045) (lf 792724804284579878) (lf 14832804045) (lf 14832804045))) (node (node (lf 3422740499) (lf 3195205) (lf 828752499980042276) (lf 3422740499)) (node (lf 3691421747) (lf 954868685058244672) (lf 3691421747) (lf 3691421747)) (node (lf 15772246155) (lf 8265105202209998159902) (lf 15772246155) (lf 15772246155)) (node (lf 7852597349) (lf 90169080578056) (lf 7852597349) (lf 7852597349))) (node (node (lf 7896026205551422750854) (lf 3211631) (lf 7674737355146901635140) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 6641602564839673528336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 7896107282434980642868) (lf 14027432137) (lf 14027432137)) (node (lf 1941733) (lf 6051198665889813790732) (lf 1941733) (lf 1941733))))) (node (node (node (node (lf 286739) (lf 16040960233) (lf 6493992581253686394892) (lf 286739)) (node (lf 119307280507017) (lf 3408255) (lf 1098987169320435782) (lf 119307280507017)) (node (lf 106115288703129) (lf 7896017190651223769104) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726248130400632900) (lf 7822320312737077985344) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 4899151881) (lf 16443580601) (lf 9076536755975767752724) (lf 4899151881)) (node (lf 7046750245) (lf 1008913529116033048) (lf 7046750245) (lf 7046750245)) (node (lf 11806492703664571351088) (lf 7527091320773662916632) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 119311441764505) (lf 882790749048438804) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9731956871) (lf 3408159) (lf 134153572876356) (lf 9731956871)) (node (lf 91276186993368266130636814) (lf 900814494413422636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933703852101) (lf 1008916278163537992) (lf 48933703852101) (lf 48933703852101)) (node (lf 70925010329689) (lf 891820488761327684) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 99516339658901) (lf 3211601) (lf 8560081975002093977638) (lf 99516339658901)) (node (lf 101716973740181) (lf 963882483530252364) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323533) (lf 7896071249239915102252) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274567) (lf 6494001586253917896712) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 7158066364012550996100) (lf 1990771) (lf 7674728317161321299980) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 878297594512916496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 7822338300747308433424) (lf 1548459) (lf 1548459)) (node (lf 134704470204565) (lf 8265105227498765598796) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 5033287691) (lf 1720445434319323198) (lf 7231862349700968775702) (lf 5033287691)) (node (lf 7046897673) (lf 105563585773603) (lf 7046897673) (lf 7046897673)) (node (lf 1728707) (lf 774706007795662878) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 11006148635) (lf 778333) (lf 778333))) (node (node (lf 26939175854089) (lf 3359023) (lf 135255500439656) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 918841538044854318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 6641611579735509680158) (lf 114912455614601) (lf 114912455614601)) (node (lf 123709958095056) (lf 972891879123910736) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 30238650343447) (lf 3359067) (lf 8707908129171172032550) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 6641512492847125954576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13624729743) (lf 7084369475098456277038) (lf 13624729743) (lf 13624729743)) (node (lf 9076870068535266164902) (lf 7305739390291907379208) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 10000375941) (lf 1675403389523623988) (lf 127552879132686) (lf 10000375941)) (node (lf 303139) (lf 963877532305375248) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 6346391613663047041048) (lf 1581245) (lf 1581245)) (node (lf 103367511432038389123694614) (lf 1098963530357309448) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 95118293049483) (lf 3514795) (lf 134151425392676) (lf 95118293049483)) (node (lf 59926672416805) (lf 123155772080163) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 954857689472204844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826971) (lf 16510050422) (lf 1826971) (lf 1826971))) (node (node (lf 114910844559503) (lf 3440955) (lf 6789194542823244169252) (lf 114910844559503)) (node (lf 106114751783085) (lf 864791194952532022) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 7822284265248361283614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990885) (lf 78074452492296) (lf 1990885) (lf 1990885))) (node (node (lf 118209782161559) (lf 3342691) (lf 1107982273947287600) (lf 118209782161559)) (node (lf 105015777091751) (lf 954848892573876240) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396644407632368042000) (lf 8265105211006091182126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 59930564993069) (lf 936823497874341896) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 4764917767) (lf 7986896951) (lf 90169885884436) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 819738699561877528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516143) (lf 8264916047727113371672) (lf 516143) (lf 516143)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7527046286980775231620) (lf 3375377) (lf 118759067680816) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 900827138461597726) (lf 103915460010125) (lf 103915460010125)) (node (lf 127007083520135) (lf 963869286773473332) (lf 127007083520135) (lf 127007083520135)) (node (lf 14832738461) (lf 972868789379727398) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161191059) (lf 3342661) (lf 8781532974780047196196) (lf 14161191059)) (node (lf 12148170899) (lf 963877535526600768) (lf 12148170899) (lf 12148170899)) (node (lf 44535388921869) (lf 7895990184446622285868) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637))) (node (node (lf 48929945346069) (lf 3482023) (lf 7969930296323065118788) (lf 48929945346069)) (node (lf 35737953558581) (lf 7527046280379342618640) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101206729) (lf 8265060178308352278580) (lf 15101206729) (lf 15101206729)) (node (lf 1941677) (lf 7969660049559096819724) (lf 1941677) (lf 1941677))))) (node (node (node (node (lf 1204357) (lf 16040927409) (lf 8560027917512914272268) (lf 1204357)) (node (lf 119309428007049) (lf 3539327) (lf 1044953869396541528) (lf 119309428007049)) (node (lf 864792845495992472) (lf 7822239221555506102288) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 102762974726246480931749908) (lf 7896125303430559924288) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 84122371432581) (lf 135256306679992) (lf 792714906867990548) (lf 84122371432581)) (node (lf 3825524745) (lf 94568940011564) (lf 3825524745) (lf 3825524745)) (node (lf 106115624304824) (lf 7527136356769936703512) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311441666201) (lf 1098963531162615828) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 96217938911371) (lf 3522847) (lf 118760544075846) (lf 96217938911371)) (node (lf 97318524510351) (lf 954857684640227372) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166948361) (lf 963886878959517780) (lf 48933166948361) (lf 48933166948361)) (node (lf 70925010280529) (lf 972885282054144068) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117110136316053) (lf 3424597) (lf 8560118003799113007142) (lf 117110136316053)) (node (lf 134702322573461) (lf 963886874261880867) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132676) (lf 7822338316140471222316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798663) (lf 7674593206973476683784) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 2483101701) (lf 16577896691) (lf 7969930265536739541004) (lf 2483101701)) (node (lf 990895282651873420) (lf 864780748316999696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 8265105194513416765456) (lf 1564827) (lf 1564827)) (node (lf 9002984002601856041108) (lf 698139315229851656) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 11476787339) (lf 3162371) (lf 7674728322658879438870) (lf 11476787339)) (node (lf 3020251147) (lf 109962102800456) (lf 3020251147) (lf 3020251147)) (node (lf 46734412128261) (lf 864778000343236638) (lf 46734412128261) (lf 46734412128261)) (node (lf 778323) (lf 11812429872) (lf 778323) (lf 778323))) (node (node (lf 44531361882121) (lf 3391797) (lf 135255903092846) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 878301994975412276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013061) (lf 7822203200455068467230) (lf 119311039013061) (lf 119311039013061)) (node (lf 876645) (lf 114357799878683) (lf 876645) (lf 876645))) (node (node (lf 47830836371475) (lf 3490139) (lf 8560118009296671146032) (lf 47830836371475)) (node (lf 31339772698647) (lf 7526956208386795044880) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065159878) (lf 8264961095818015064110) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15638257865) (lf 828737106817253384) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13221666949) (lf 16443662549) (lf 6493992582353198022670) (lf 13221666949)) (node (lf 1400995) (lf 85772107800600) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7084261376612771282968) (lf 12684992669) (lf 12684992669)) (node (lf 119311441649815) (lf 698139315498287116) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 112709673787525) (lf 3227913) (lf 101166210285606) (lf 112709673787525)) (node (lf 90673421238059478307651620) (lf 774708756708950046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172895966150788) (lf 819750800162471982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 999920077649821850) (lf 792723704772952100) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 114910844559497) (lf 3375425) (lf 9076590807967389319204) (lf 114910844559497)) (node (lf 12953460911) (lf 963870381587324982) (lf 12953460911) (lf 12953460911)) (node (lf 1663051) (lf 7822320294045380313118) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 7231790284410349322248) (lf 1990887) (lf 1990887))) (node (node (lf 100615985488007) (lf 3260777) (lf 9076680890955053170744) (lf 100615985488007)) (node (lf 100617327796375) (lf 6641539514444890226704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1712333) (lf 7896026217641687826484) (lf 1712333) (lf 1712333)) (node (lf 13429720636300764741676) (lf 9002983960264349253640) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208302727) (lf 16577880247) (lf 108861583835156) (lf 11208302727)) (node (lf 100617059360903) (lf 878307490654584856) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 7527055291976643887128) (lf 12953575583) (lf 12953575583)) (node (lf 53332287348761) (lf 10403037198) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 25839664226311) (lf 3522833) (lf 135251742343216) (lf 25839664226311)) (node (lf 8707709976289488486564) (lf 954849988058832926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 918834390011314230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338079) (lf 91269868027942) (lf 6510338079) (lf 6510338079))) (node (node (lf 1220629) (lf 3260743) (lf 8560181053094384680996) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1008913531800387648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162629) (lf 7379508371979579588652) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 127552476479496) (lf 15906709733) (lf 15906709733))) (node (node (lf 31337759285257) (lf 3309941) (lf 8560262135479863541828) (lf 31337759285257)) (node (lf 35737953558553) (lf 6641611572038928285712) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 91268860657676) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1204359) (lf 15906513073) (lf 7231916387398939181068) (lf 1204359)) (node (lf 972878684850667656) (lf 684626312694005776) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 7527136352371890192400) (lf 516147) (lf 516147)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 7379382255801213173892) (lf 134155989614776) (lf 1044916486001197076) (lf 7379382255801213173892)) (node (lf 3288637449) (lf 95667981148206) (lf 3288637449) (lf 3288637449)) (node (lf 1597507) (lf 7527172385566955733016) (lf 1597507) (lf 1597507)) (node (lf 123709622493337) (lf 738675561106538518) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10671480967) (lf 3227943) (lf 127557308317776) (lf 10671480967)) (node (lf 105015240155279) (lf 1008900885470511148) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745161) (lf 6641602572536254922782) (lf 57730333745161) (lf 57730333745161)) (node (lf 12987084341976450695248) (lf 1107993268392067099) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7969876236634862157862) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 1008922871206674499) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854107422429315212) (lf 8265105209906579554348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257863) (lf 6789194527430081380360) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 4630618117) (lf 16577880243) (lf 972854493916626956) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 900827137522073616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295240175770) (lf 810733705034629144) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 42332338626565) (lf 3260675) (lf 101166076067876) (lf 42332338626565)) (node (lf 15772000427) (lf 112160655638595) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 963857192145567774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 614427) (lf 13288128539) (lf 614427) (lf 614427))) (node (node (lf 10035389090457605750796) (lf 3522869) (lf 16509829238) (lf 10035389090457605750796)) (node (lf 26941189365777) (lf 900827139937992756) (lf 26941189365777) (lf 26941189365777)) (node (lf 119310502109321) (lf 7822230222052832739358) (lf 119310502109321) (lf 119310502109321)) (node (lf 843843) (lf 118755846455323) (lf 843843) (lf 843843))) (node (node (lf 87421443301523) (lf 3408225) (lf 882802292578353200) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 711654512695427088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978771065127054) (lf 7896071250339426730030) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1908937) (lf 8560172030501967134728) (lf 1908937) (lf 1908937)))) (node (node (node (lf 1006706695) (lf 2007221) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 6778363941) (lf 711652308504789016) (lf 6778363941) (lf 6778363941)) (node (lf 4362592311) (lf 7895918115857467949080) (lf 4362592311) (lf 4362592311)) (node (lf 135804116066455) (lf 792718755963994124) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 95118293049477) (lf 3178765) (lf 127554489745446) (lf 95118293049477)) (node (lf 97318390292645) (lf 810734798842003486) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 954858788983832622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6241820749) (lf 972867689868099620) (lf 6241820749) (lf 6241820749))) (node (node (lf 936845489248256136) (lf 3506497) (lf 8560118002699601379364) (lf 936845489248256136)) (node (lf 11879686289) (lf 900827140743299136) (lf 11879686289) (lf 11879686289)) (node (lf 1679563) (lf 7896125284738862252062) (lf 1679563) (lf 1679563)) (node (lf 1925315) (lf 8559955857719852957704) (lf 1925315) (lf 1925315))) (node (node (lf 7895918115861830975622) (lf 3260781) (lf 8560262128882793775160) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7822131135164449013776) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027399313) (lf 7822284277342989189172) (lf 14027399313) (lf 14027399313)) (node (lf 15906726093) (lf 1071931486695702536) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13355835527) (lf 1112522164304265398) (lf 135249863294996) (lf 13355835527)) (node (lf 819750800901554310) (lf 918841536568459288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 864796144030826654) (lf 6715425574329711493144) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 48933972287513) (lf 972862741193359374) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9961376916589078724614) (lf 3162391) (lf 127555697705016) (lf 9961376916589078724614)) (node (lf 8707709976289488437388) (lf 1008893184392585246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 900825489059938368) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321431) (lf 972874286937866288) (lf 15101321431) (lf 15101321431))) (node (node (lf 10182981044251920580612) (lf 3457353) (lf 8707908128071660404772) (lf 10182981044251920580612)) (node (lf 64325255864357) (lf 954873085252239432) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947140) (lf 8264952087519248678956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933))) (node (node (lf 10330573011789929414664) (lf 3277175) (lf 7969930297422576746566) (lf 10330573011789929414664)) (node (lf 3825639449) (lf 7527055287578597376016) (lf 3825639449) (lf 3825639449)) (node (lf 16309215443) (lf 8265006136212335362102) (lf 16309215443) (lf 16309215443)) (node (lf 1648378493627318318) (lf 114358605185036) (lf 1648378493627318318) (lf 1648378493627318318)))))))
set_option maxRecDepth 524288 in
private def p36010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a129b0d36101211cd639a84dea6c323744aa897b09bb128c26e535f84aa49829aec69904394d6e43e83e68c77081c05146378c6e1b1431d535990ee1d8a9abc65b109926b60b28609037a1a14480895513594d5643e866689ab12a426a535389be4d4608088eb12e94d3e3758232a6731b44366866092cf259c503807126714d36021860902ca12f40de896511ff281447f439b8da219821c7c39b071e10fa9a5c55f0b794d263e087d6a62b1e7c255853126294d1e18d928aa68b1d643ad802ea687196436b528f89561e74298928ea6831e543ff42e18f2a137a05bc31705c202dc16343dd80ca4caa1ecc3d907ba10fa99fc95514014cf650389cb0e9125b612a82848cb7196c4b649f9940a27e299dd3350ec54b2e9658090a67325cc969533787a60a12996c4a926594cd62b187caa5974b2c4b35333845a0692998c03925894cb602b932ca65f1e84948532d8a7a1352995c4a30f2e18fc2705329863a4a2a993c21701494c9600980230f06189426a5323a4c625ca990c2ed0b2603aa962c4a10ee2181c25e4669895614ac96246678cce1b2c334531f8d1e4c762fc8664a637182425e53198f0618949635231895248c246dc9bb11b54c5e107807501450fa63d4807909ed0f9e1f3843307d123ae4fe88eaa62b195c27b5313802e004c0ee43b18a9202921d6c3b1085a0eb2988c2230dea11c4457922104794c3e38284e50cc149860429260a61b07243838664a61706443758634a6131784983c7010e5d0796023809d003a03aa0f0c1e5003e0782982d305260e432415190fea60f0a9c15790bea60b3ddc7b682a51ecd3de67a88f7907063d9a981c25300a2099a980c4630dee4a9a97fc55f0b714bf60b5819c925727bc49540b98b7e16dc05c8124a5f70ad418952f98f0e09ba310c6210dad4bde05880e6a5eb0464017428788f611f414352f398ae314c1f78c54a5e311e41f052ef82d6077a916d22d06254bb60608d14a5d705ac0d152e98e121b5a973c0b102494b9638286d6a5c702c40755243844e490c36b52e18f560a1a399c6c30d8e16da398c7330d861cc296fc3c325bb28444a2ca0312894b6e254878309ae1bac317848c849711f41254237844a08da96cc5fb108127c650389f0a5af095c15e802e892711d424952d580421d8a969c79909bf128c26f52d1894601c427049f593d627d2967c2550f4e1d8a328c1730ca2180a966c7a700ee0a0a30dc61b258d4b2e50388d4a5934b044c6497192e2281446949979406265a963c4a90a7e4b1602684d4907b1d8c41e86d6a587118424344bb894212ea26dc4a309b54b065028970a1e343c496090df05124322960c2a1052a42ea878d0bd21e20a3c86a52bf8d921b542cc52bd80e64aee03c85b8a57302142dc52b789421da428884baa56b157c2cc52b38e021caa41cc8390dad4ac6958813902564132958cfe302663ffa957c869114d03c60b5819e81db03b400a80f0a55b172409f523388f648ca953d2a70e394aae1118469035e08f2432c7bf0bce20b242bc86510ae1d8a954c71f254f122c2c4c9c5138e257a124c2270491160e2c186b30b114a9636d867b0e314a8e374885d11554a86325929f9196244224ec6ed1151069e45388a9106e1df43b141a18342005c0d3449b84a6012c3c2839f04d9029e24e842b09350296053801301494a7603a80a49177015c26848b9802222ec45c529b8e3e4a664589297941626f294ac9c1120f280c48352938ef2133a948c25507a20a1246cd27511b14a3e32a84f6a51b187c31586d6a51709543d08282a51302dc1918124a50f0dd421f49ab8dce1672460c8c113561a124fbc4a904a6016401745918efe164426749e58dce1b5a462ca0513c9196e46289f68b4f168c2d3865b0dad4a163c3805909a54a0e4dd896c923718f434248c99192246a05dc22b01754a0618c8315087d49d64f589aa91a3245c38f88d11391243693a890ca4ff1fe4199527d8f560a1293dc255050d49e60b581dca4ef048c1995275941a26f2939c199031200ba938c187032a00ba11ac6eb0469092e38482270246092a92cc22524b149be12a87ad050d49b62268498a4d71f3416b526992d2238e4fe88e2a4cf113c24c5257844a495a932c96b11fb27ac47e49dd93fa277249fc8d1127d498e5038966a4c31eb4142525f937a267e506899ea49f26fc493ca09124d26964e389a49347089c92748cb9196268a92ec9a5138e251a92dc225249d49663779257889a08da92ac6ed0b3d494e4b38a071351123e377848ea49f1bc4927525192ce281c4e9524f88b608da926c3eb066f10e419b524b81c208da924c25704b210fa923c2bb05f5491622c87f7115548d614790d091eb117c91a48cd919a23cc09f48cf919e23d2921c173049124de5048936a48312b425786d6a47f17dc325523d86da48ee15d8451087d48e6229818f091948de11b823308a6068a91ac367078548ce11381c7049148c63c184d4a45f285c243896191a22582916c8b1142624c64f78930925f2834497522b82d600ba914c2270495489e2fc8634a44b255c911ca0d1219488650a8915938e2452505ca0d1415487e5058a0d12ad123e11280e508ae08da11ac225032208d2246c22504691066247841909191c8e11186f708c608f2390c7230d5e1c8290ec3f708be123290dc5630b6d) (ReplayFast.packedGroup 6 0x1a6034825120de3fd48508165007602ac45c53cba18a4ecc9d3934d278a01dc9e593cd941a05729e5ca03279330ac9e3d0c3218e190485053c5a1764f0e85f8299219148c63179230a74f013403c84f70e9613543528a0300f20fa49db84f70e960134269855f0b7a1b2c02684d509a61b9c9d393692783217431a53b980f227f29a6c04d27721de426a86a5269a01e498d90c4a69b4ee4026877909aa1a949dc934d21894efe40b85baa77343149dc807926e54ee686293b926e54ef676e86d6a773013450190c509ee0fa43a584d52772085c9d8524d88f249329dcc6a5274f0874317889aa0bb1c2412350178af212ea39ac7350975280e501905d00ea405c4fe93a70092011c02693b92189417603a901713fa4e9c024804d002e4314502820f03be078c23d92290d961b0c38186ad111a18e282dd05d09f6416a9ddc8b712c9280e03a93a7002e280a9dcc20f012e4e949d9d045025a3fd29d2cc2b247a4e741948633185a30a433790c6a02f4e9c00b8075140601d410693a5217d247e48f8274a027405c2889012a2db146c287916ca74f4e9c03a93b2a5934b2496953b78f4a13da82fd05f0a0a41729dad05f0a22416a8a2d1490a224512964d2c90ba54ece051820d217d4ec6864851b218d4ebe2bc92b6a75b227c41b889ca74f0fb403a90c5262e431c9d289fd0b764c6c1948817217a434c05387170906384a9d2d0c9274e16ec9d28a09055642f29d5c71721a50e961d28630a7531dfc26953a793fe43249d2c29921754e860b58a02a73b1b2c36885b8a73727fc9b953958aca00ba9b9d0c90a0a430a9a6c9fd2637431c28190c2a497032401752378e0648a28bad17522aa0a448a4517585320aac8a04a0d8b76282618e8a078f4e0a0a502ca0522ea13ec8b54a058a1e140c8b4401191fa0042501c1df03c611ec384922893ff1eb427b49fd8f3e13da194d2b30e020ca24f7c1ef269905ce9208172935b07bc4d649eb81024e924e7c081274118ae295862a939b089491b49c78a7a4dca2c6c4a90b19271603e939c9377011c9cd49b980e64e5211fc223047d26de377924a84cb093c13244b9894212e225fc4a1097d23d61f788f48483088c120423d844608f213ac25104e9138625184e089c7128c27149638a2a4c6a4a4c9631291245e4b189169217258c48548f792c623da4a9c9c712a5266e4e389c49317271c4cd4955938e262a484c9c71211231e4aa88c691db255447648dd92aa2372461c9bb118525e64dd897891cb26ec472498993de26224bfc9ef12fd23ce4f788f292fb280c4be4939940624e2491ca03124525465048950917f282445f4985941226124c0ca0d130125065068940936b27ac4ff499193fa26422aeca070ab9238650388e0916f281445b4749939e1d224d9c9cd0e911b064dc86c0936326cc36049af936a1b024c0c9af0d81254e4db86c092a326c4360455d93021572214c9530851253e4a78428929b254421448bf929a10a2008c8bf002122f645e8010916f22dc00848c391860042463c8c700214d3e112934e85c301ac17043b1842e0ec21f4c4ab07d10f7628583dc850f095414352f984a64be2966c255259919462578650a5a701c496948bb895222ea2c8c4a90b214a4e2549292a51301f49444175845205d2163c257058d0a0e12a8282850309541404231844a08c2119c225046508e6112823884df094c137426d84a609b2134c25304d109ae129826a84ff095413f44d18952134226bc4a909ad13de25584f686ef09641bb4603895e180a133c25304cd091e1138246849b089c1264245844e0912269c4a909a5133e25484ce87bf02041ef529b8f524a6a997c081265d02de12b80b6a68f01f49a3526f810a49ba942c4a92509491637692448b1b163426953a584aa09fc0ed8124a74700bc3ac8282a74309540f0811104fd4a760a5929ca73f06fc017539d829602829cdc15101394e66082802e85ff01dc12a831b05050be617c842f05fd4e5e36385bc8c57013425587830cd2134c315861f26e9209e4048826a4a74b149298688a72b052c04e539382964c9a98dc043263548f636183298d8e16e2192c47924790a1603b8255259a1e9c192832905094e464df871aa67f01dc99b492192aa2482142c28507970f2c21f527d8abe1672480c873267e24021efc25507be49f29c7c8b912e54e36368866aa7171c1433243d384aa0f4c3d58280a7131c242af85b6a70f0954142828307964a0299bc255266d4e163079383937e26565048994a63712843b4931aa6f7128c9bd53818c3e1b5a0b9c8390dae05cc301462d816a16f2310c62d0c4112f625084bc816f1f2405b52e1810209541ef92e0a6ff1e3c26f526184aa49829bec11b005d4dee32084e0a4c30f449305379816a1b5a99bc7ab266d4da61099368a68719749a1531581064c5230ec61d0dad4dde2d886d6a53712ac041865f09ed0036006810094031ffc3a1887293971bd494d400f8f261f0443989fb1402281c4aa89cb12021d2400781bc93b7281c4ed53758abe1b5a2dfd3290b7716ec36685bea6e701343bc92c70d4a028a9b8c7710c1a2132473ca0511cd27a64fe89e8a6df0b449b6c76f0afa4d229b5c21526d30124051532d8ef24cb29b3c11501494cb6313932c929728344a58428a6cb05940f78609008606029b1c1f90c16)) (q (ReplayFast.packedGroup 6 0x32848604e0182fe01dc5048e010b76433e8678068a28b430c867c53521913806034817f00ee28247008067216313e4861852b219a4304850878b0ed2081c8378963211b49443d94e01a18a01a40bf80771412247e04c809b00ee095427c90c3095614ac3d690cd21820a0c3c5876906021ecc4e989d113aa498c473899101fe258c08085d11fea41bc0548569005e060c074430388ee12620bfd045217643140bf9013123e01a427c8e010a92150485e90c1218e01ac969830312ea23ac080800312e6498c9628291217e416e44790ce9c03380414a90c89c0305fc85e4d598ede02ac01f82d1018e49a425d491f80d2247c0bf90f097030a548bd46898aee4ada2e7cb81256d05fe82290bb02fe38040348549218e431403484f925a625dc93a90b10d1225cc47085350a9235642e781511fea02ac01f8579018935669d980471376007c03a90a1278e4eac343868303ea07bc3028607217e41bc0d183a1219d173e862806909f24b4c4ba899121621a2482d85cf0ad215e42bb8ff52196079617681e48d1313e42a490c725a625dc93a81e90d12081c85086411ab11a269d586890d0e181c304863f211a220484750b18a824302700c06902fe247e29a90c282ff38040bf8069216242ec86190c909f24b4c96089d1123e43043b487b2a16314fc863508ba65618fc9e54e01a17601a40bf866d0a96247c9e18e012191417e37188a29c03380403484f9218a417c026812727660274861801d25a64c8496090cb13a2351282fd0c500d213e482d92c92185416e9d590c4a0b3181426b877f0f06422c3059186a0af10bc11b4e0180d2083470050558ece1eca700c1e90cda13e486290c3278e4b4c4bb92751ab34eac3434d458eca1eca0bfc17f2175280e1e681e282ff01a429993c3218e01a403c84f9218a280c0bf89bb27664324650cff501fe15e45c0c96913221742575c3a10c6105fe1068213219207a4850906f0086258c304816512d623f40bf4a0380d214ac86043bd82da0faa10ad2c125a507ee83790bf03f6431a034c06900ee085405280a3008e27fc9e641ad818622e20c5c18b02e903fe01f93ae80d3411485d8069042a280c1de81ad21424b4c4bd89210f3201ac07f905d03560ecc5754aed8ee212f207fcca101fe06ec575c275060642f2034c0692772430a0d6c06927724efa0d5c1ab1ab206bc70041ab836606c46a24069a08a43c485d821500d20294093815121860ef486292d312ea26447fa85bb0ba215ec40990ca81ff417462c4069877a085450190c500f24edc05280a3024e00c4026804700924174850806700d206ac6ac8aed035a03fc0558ff48357019c86490bb035606c47fa90c104a22e0405593ba80d3019c53c90bb1fea433403480ab061a16fe4748100877b085486283bd0b7e415403b89ff259a416a2dfc3bd15d6085486285bf11260ef486282150b7e4ee482c8291277e415a2dfd05f276a01e496643bd842a0ef403b89ff216201dc0518047014a16fc0ae50b1877a01dc9cd90c487d342c408043bd87d22bac44983bca15f01343bc84d2877b42fc1f483bd21764efc9ea5013826642f248fc7910f3245da1f4d0c526e60ef610a8a03218a01e41f489fd276e13dc3c490af00ce028c052804d008e049c8a29013015645bc186917102020ef4475891ea2e3460c2889170a2df4604288916ea15f42bc966c04d01452bae862931b00f227f49d8421595d6085c10a93a7269a280c96690c3111a0eb4850906f219e4f141c090bea78b379c322888721a14b3696693c4a7b31e9c4048282a79311342464dc788ee0912575d04527924e9c9a68a031b8e024c57587a1050645b640485ba95d72bac501934d274e371c0a893c927b2084c86190a1218e190491e916d1c4e223c837860b219d4f6685d90bf27ab0a4485e53c9a7924e9c966c5bb10124b329e4d3c920894f2e4bb92750d0d4f269d3934d15d6280c6e3815121e1371e2dd905d27924f2c07c93c71012371a9e9c47b04894f2e9e38d58a78b085c9e253a780f227fc4fe8aeb274e054486490bb052a42f29d3c079274b011c050534da18a4d349d293cb218945d603b80a0a2db4e744478634984f45d48af9143052a453a575cff5218a4e9c8b6821727aa2bac8608c270af20854860923d273a4ad4446906f0c72433c3068e20984f3fd486293a722da085c9ea8aeb218215e461353bba7764eba613d0c5276616ec91e92b527a6309a575c07913fa27fc9e240ff81fe2bac85853d5a74a4f2e86184fb21814e9603c89fd2182144486450b191d622f2857d0b10a2242ba8b6d045218a4e949d3916d27954f3e3048c28a74b4e9410990c527664f549d3916d140616ec9e993c8a74b4e9c9ea90c5276645b450185bb274a4f3c0ae93d7863a4b329ead3a7140601e44ff93cf04264f129e7d0a1218e019c864906f21823fd485d896302ca00ec25080ab04a24eea8b6ca0500f227f48b6916b0a2245ea9d3d045269a4e9c9dc93d5042a085c98c90c5276616ec40b815d279d4f569d3934d279743149d993b9140616ec40b815d27914e9e9a693a72796085410b93190b7643149d993cf27a7024c0ae8a0927894f3e1d68c0b217e41bc1c090cea7974e9c9e58213279d4f463818246a79f43149d9934d14064f24049815d0b764f3c50490baa79f430c25192d312e6) (q (ReplayFast.packedGroup 6 0x15ac30754498efe1352a23c86b03520f9a92ed25d0785511622c86e3114d510e1e192dda5ba22baa20c1970c6950fe4a28910a87b1b8ca08543b8f4e0a02a1cc07d066550de2fe8174a86b0a348c75433933a24fc1c554318be61cc2a17c78104d950b63729418a857496c37882ed11514fde225834f27ed50a62fc8662a84f036492d542589e21d8aa11c273078150861ae9307882a029a2f1c5e3260d505e3719416a83f1a4c959541d832e0eaaa0dc07d005d506635494178e021cb2a0ac7010bc61b8c39754138dca4c22a08c7ef1151503e3f880dd05f5503620880a6a8172244453494d86ce09cc4a689310621501e2399406a81311cc22794078816125aa02c46f08e234caa01c44f06a9500623888af27ff488411f53fd886a0bda9fdc19b0919254e4a98a14a7f31bfc348872c86ab0d549fbc47509314fd643888aea7e70d9c4a553f18d3a1b8439653ef82220cca9f6c9a514294fae3c28268a75318d4318805727514fa602a8266a7cf06a443583e4a7cb1dec134440988e6102424b52ad818203e419f823f255a4f8e4798912a5df081c97753e18ef64f7e025826aa7bb4ee429a81cf01454ee629a93b88f9305ac105804f0f914f6e02781a5044a08bc36b522b80f648aa9eac16d06ed2bb63068aec865701f419553cd929624d41c45333809e4ccc0d2924924954f2e4a5892505b54f1e01a851721614e9e3c393a6a71f01549c753c58e0e48a29e1c43f107720ec1bb5333809e4cca9ddc78700b20c92948c08125210e8e02a83a304ce115c97e43a780aa1e141d3826ca76b268432353b380a613429d8c78700b2135a9d7c2c7087d4eae1cf826ca74f016426a458d8ef214e42c653a180b2422a918c05724611636029858ca73716144c489aea7331de498d53778b5e4dda9c7c77b27170e74136537b8eea12ea80bc775202d15862b087caa6e70db41f2535982d6092210ac21511a54d360429386a6830204845533fa6424e1c3a5826d04d60e3416f9281087e0f3c13f532185ce0e64133531b8a52134a972c7ad05054b3602f82e112e20242177c39905dd4b2603b80a2a56f152402593169363265c4d852698f0a09b20b1c1630141461e1b6847907c9460e3618664a303070c0ba517780ea08340515171809601dc845516f8ef609aa8a2c5f925c9433e2fc938aa18f1b9c93e50b18c1212f2177c2ef04cd1386320850309c1422e3d0877b064b25b4141826d064a09aa82dc33d175541663c3826aa0274f5c2dd4eaf85d209aa700c1ef19431d0c32088c1918225da52ac165015600ec52a4a8f80ea083404e4a5589464e3c3a14a0d8096099a008c043094205940089364940f231c4bd84e293af01dc04e49d580f214d405049b58e12092248fc04d0a8202823e4c629034516864a183c28b37166c36385a08f7b1b0c2db479782d64e64977432b8656281a311c47b07c91876311861c8e8701bc9bd473590a21d8a386c831258a21cc4da896a8007000c82242e5887e001617287c90009173601f85790b991a0e38e8951137d17362e8898f131a498c9608734896301ac170830726a10f663d5828286530b0c3b141fb8d961b442de40b38d9e1b542dc4069a6460b82001c0b3000601ac03484f9218e152429f90c921821e3c3b484df02ff4b044e887b282c71aac04e41038c5e135a059c00300d6431426c817f00ee01a427c866d016612c42a587a1050625b418083b303f6058c99f932f1d5e43449e3932b020625dc93a86830c0e416a0fdc00309b205fc8628077141a404a0b1c06902fe000c26c90c500ee19b405984b10a961e844b6828300d6095427c90bf275607ec86883df07b2428404d81f502c507ee85f866d211607a40fa81fb27424282081c7170e1a1c440358797265618fc4ba897711d627a44da8103020221cc0578743106611c44a88a0f268222c20b1c5bb0652202c547816287b316ec194880b14aa058e3de9358816702cc03490c10a824322059c66d000601ac86284d902fe01dc03484f90f621e3c2a584df009a25d44bb92c1132249d44e88d4502c64cfc05981272766027486590d10b2607a4109863f20b21a12059d0c500d213e4059431589b216ea0b1c78f00d6137c96089d11a8a25dc93a804d0cda01dc0b1812720264ecc04e90cb0b260bb407681e90efe135c0c88605043a1a141ef863f21a1058e3c7806b09be25d44c880b3a756174a001c00307b2430a002c0b3058d000e00190cf2185000e86190c5000a04cc0bf806909f214ac18a80030ba626444ea82ab21821da43d9878d217e4cfc86840038a561eb403b935f050611e41d984ab02660ce412a90c110121da418084f91942433419980470f160b043d9802f13a627440b1926311ce23fc4b1906f274242840338101000612f433e9144862b05fc03b87ad00d243140028283026620248588067123d00160348005062a430a1ecc069062b14cc863400582fe01dc03484f9218a3804093901327663ac48618a09137614d429587ad26be43340f490c921820a0c1d9878b0ed20c0418a87b313a627444ea89d724c623144c8927512c61ffc83787c1040e432c85082ed00ce00142e686870ad2190c07690d1045a0f62002c5c90ed2274c4e8926311fe4adc25c8005228b19bc0de4e01a17a01a4700914502fe01dc4dd90c500d2328627c90c30a56) (ReplayFast.packedGroup 6 0x4cac9dc85350dfe126494783471ae222d4769528f8daa1b245938db91b824c542e285991b753cce9478f3329e9399636a86cf0d921b4c73282cd277954569478eb71e6653d475a83051d9953d62d98ec0a62b08a411584a9009a00ba947ceb71e5e53d436a86cf2656203c2de4f339e5e53d47998eb69e6b0b3476d4f3389b21b5436785b7101e4caa797cec3045608a44fb86d50d9216641298e45009600bc7978eb71cb208ac1148253009600bc4fb8ebd0d921b4c2bc84fb16f23ad414a82911d923ae42a4938f0c663b1c743860917153cbe2558ec09e4b10f421b822b044e04942d9832e931f1364a88400989f600fc2e885cd131e002447080c69c8b3adca9294f52a2a391479286d50d9e203c2db4f259cde392c7988f2b1e4a141c36a8229044a1b24115829f1dc227dc2cc854f1a113c96114822b0af23c644fb8f1b853e3b82722d5151d9253d44078e449e2721444204e459e661b3c3698e4524c2224c99b86651c8f1efc4fe4e45a62a54bca928f131c8e39347228e530a1e3924947952c9e273c6c789928f1e4a144c79c88ad1e693c9679288ad1e413c4e7898f170a263cba789c5170a3a3c4aa97c7bf0daa549436493150b323adc21884372a5e38cc7238e451c8615e4729849509063832a97ceb705523ae2a89c87d07c94c5611582291e66549475b86d50d9e27dc29489ff0b7a54bca899531262a547c36786d324c2222433253158a52224c3d68225262a49ec08a8bcaaa633adca928f332a5e08ac11489f72a620a7c86255318a3a54c298ac43708764a3c98a83e4aa6308ac11489f7053e547c4498edeaa5f14a44ff8e4d26be21f4729952d915a3942a8cc77708761b4c3e28763111e22244204f33aa52549436a843d0d9e10dc11582272a5a0cbca8c85bc9e373ccc2898f1aaa5b203ca7a552b90a2229aa94d5151d6e392c1498ef0aa4f0aa47855525aa2a548c76455178a6e545aa91c81b29e9230630488c0aa432bb49988e92aa3f0a7c1548ed8aa3b223c453551b9102229aa8cc1610249545e31284ceaa2b3adc1568e3aaa2704ec09a8e68aa231b5436785b6896302ac09584b0a6a701ac9a952fd80ae4bf2a87c7c5259d54361478ed6aa1712a42558550950b19b411486c90da608ac77d8aeb1d1a18cc30481ef150a2a040174aeb8452089436486d3033e2bac0ce55098efe5402a83c06500c6018477e8ee724c23a8aa82c2af054e3be49c58ed6aa071dfc29b95018b16134a782ceff09563bf42548efb0d9e1b24369888f11123c143188f070cc2181c31f8b9ca68b08a41159344a9ff04e42bc8beea9fb02ac09580c69ab315f46ac54fb93c24a0c25d54f9a9f201640268e3ca9f339140258edaa9ef1bdca6446558caa0f92a7ac4310d9222a2a79c229045609ac1298751005d53c62318488a9df4cac2a094eda9da0a2414f8e3ea9db3b541498e3ca6574cac15082951da94cae77082891de14abe3748455255d230631f88c1265553ae3d694e9810a4eea3f4c39f04d11f7e3ef87e90ec5539e3bf877d0c615396383887d03b61992a5bc45b0de252dc454885110cd45b62ee84e5024645b2a71c94512b5538692d804f294507660e981d9005d537e160833290cf1f9c3ee876290b321644338762a9bb0d240448142a9b711ec38381db0491536692d86f108b6123402784d725b61f9c45554d788f6071c12254d58e0e072412354d38e0e072412441d788f6075c122538188b61bc43f685d70abe22ac9c08596a9a304fc47bc8f71391533e1a4808d028553363c1923109aa038411c54cb8da21b3433254c9847e0b76486871c85b30b7420d82d8a98f1a3ca5454c59416488c2389485047e1fe4a61c0f30b814e36382938d0b8153062fc870509ca1a2c9878663262321ac0d49310a3e3175c9a54fcda3e23f342809200a97f1bac42e94b68e57043c27985ba8dff1bfc348872aa97b17dc3398612a9471bc4a5154bb8d861b1ca2a54af888a0cf4a5754b98de252de22d88a6a8c71bc4a3154b58de248e219ac6bb0ad61842198c335086a0cc2a59c70503861a6433254b183224d3aa57c2b505b552b63f68596a95721ac1f154a9832218caa53ca11115d529606d925aa947116c246549f88b6527c92d54a1868e51d2a4fc58f09394c263719308a93b1eac140549b867651d2a4cc7cd291d525e3008174a5ff13cc97f549580920282a49c415092d51a620a9468a9231b8ca47c44f11515236371872ca91701f413f5489a6be16eaa43d29b13fe0f8aa42c4710dfa22c2a41c939070d52062b280baa8ff113c24b547d8f0209aa165c2cb070949fe079927ea8f7252c49282d6a8f3217c1d454778822125aa3ac44706ce0fc412e838528b60b72a39c78104d142d61398871216951c648a8932a8df09cc187546d884a0e1aa35c5d902b951a62268496a8cf11d41ab84989317516c1c5493d86ce0fcc35ec389126a24f44a5898b0d7a184aa32c85d114d518e22d88a8a8c3157c2cb545f888a514c4ac84870842107ca2ec2db0712516e49c8928a8a7249c49b9452a8b3116c11a5457817a496aa2ac5e5101204542de44f5821e201427a85baa8a70b6c2128388a8a3217c453544f8d6e184a084c56502111fae46189b28fc31fac3f08762a89b1194457543d88b250f206ac083043d032e06a80cb005d042608480baa897)))) (q (q (ReplayFast.packedGroup 6 0x239c47f83dd1e564b949af830106360ecc73c800d801a06f2176c05d1d0e38fc1128127135a39e409481311cde3cc4176858f01d9397611486cf0da6089c04083df07a2498433081e6829f053c4d64e3f854e3ac252ac05d1c7e397452a8e9c9cbb390c72e8e4a9c7f0174775881f1c7e004c5048e8a9cd30174218843b103e39dc75b87811dd60bac02a82690756223471f8efb1d7138fe7348e4b1c7e0a647214eb98daa207c75b8eeb00261b3ca884eb79cee017475b8e431cba20747254eb79cee3adc40e8e9c9d6f017440e8a549cef207c02e8e7711261b543678e871df6544436786d525723a1a460c2250456230273bceeb00a239da745c6cf0daa3bec2de4e879d163a1c7254eb5809e056a32dc65b26e139e674082a71cf13a8675482a71d3d3a2602e8e3a9cd339a47444e9d9e160a9c76c4a55855e2952745ce8b1de20a347704e8b85360a9c76a4e899e160a6c7744e879c7e0a3c71e4e69855e0a5c7784e5d854a0abc71e4a559c960a8c77049ad8456089c18d8124931f081c04e48c185da039a2e7c78105e609aa02ec8c1103a173c75a807700ba3adc37f898f1d85173e02e8eb905220a2c2e748c180ba3ae476482a50556173e7588aeb1d6d017636786d300ba07a41098217041a173c52a8255266e4c543328e5d135a27fc7878e9d1d823b1c7438ebd1d9e01bc46049ad84aa4c541068217042608a411584f901324d14017896d09560ecc74e8ec11d0e01bc75e8ec70c8226b272ec7a11c8b10344b64a559cd229522e7c07300ee01e42e78a55a9ea29545758eb08b9f1b3c36a8e8880bb1b54367805d1cba173c039807700f201d47508ea3052a3a2a2e7ce5d00ba08a411386ff008e028c9a2898f1c8a3a740ef81dd07aa173a722ce4525223a7c75182a11d51263e179898e9d173aa4744cf350b8139ee09285c09cd310c4364951c9cbb2bac02e8229044e3a7403a81dd07a23ac440e8a5495d7012c77545cf8d9e1b4c29a85490cc1017602e80471ced0ebe42f83ae80bb173c02e89bb1ced2a16114822b1cd1017603c85cf137201740594a559d6a0a3c76445cf80ba3a2473d8a5500ba06a436786d3014602742e781451cba391429a85490cc62bac745800305122a1477f4e5d8daa08a4367822b04aa397273dca5500ba3a24051931504aa39ea744c6d50d9e4af2722d32b1c8939ee2a094ef1c8b3c04a868ee694ab017436a86cf0f023bac13582f3257a1bfa02ec05d02a6055c37f807708621b24a8e94f480bb39140d486cf0d921b4c052809d09f215142a3852f00ba01cc03b866315d618cc7458e890f023bac13582f314aa3c6474a8f2b2a463cea52ac2510f220a5473d8e5f1dfe3bf452a8e8c9d131b4c36486330d9e06a43318e891db63b74a918edf051e3cea76ecf2b051e3b7276dcedb051e3c62744ce95051e3a22775c2eb28f93a2e36986c90c661b3c0d486631dde3bb47758e8b2a47190430481ef19554eae3c293aaaa2f1e0ca8b55158a02137a9d2c1532749544e114822b04aa02140175511941216f277dc31b00fa282477d52bb8dfa08fa77dc6d50d9e544a73bc6d50d9e4aec73b8efb103e544418d9513a5ca16daa88cefb1cee2074a88814b2a0638eaa88ce771df6207411582272a063b2475a8e3b00e604941a9898f051e3ac2a81cec905363ad277dce7725763bea77bcf0905263bda779cf0305263bca9ded22509113bee37f807f0daa1b3c2db86ff00fa01cc71d881b27b13b36780850d1df939de95d93bd103e206c2ee8e770bca1bfc0098efb1c763b347644efb9c8a01e405282171e1d3b3628c851f055a3beca818efe9cef10f421b83331d6e39dc72c8ecd1d920a542588eb525ca3b02a80c5190a3e3c5a972c08525c953fe4ac8484a9e724ac4ae53bda77a4aeea79880f1022204c37f86d50d9e4aec71d92b927b14aee36a86cf257553d675b8ec9052a3ad2a79c813101e1bfc03e80732a514f669ec8ee7055a3bc29ecc29305363c029dec6d50d9e16f2947c2a91dd13cd601080230f365462799c94b13793cbe37f8eb71cb204ac09a8e7700e638ea787cf0f1e5e13fc28a8f289e1f3c3c78c85091e2d3cbe7978f2a9cd31d443a9802e9c8b1dfc026853b2a011bfe37f8eb71c8a094c12a932a9c8b3914799804b1cd23adc1508eb09e6739a47228eb7045208ac01782ab05420a5479a809d0ea23cca79ace691d6e08ac114802f0ea2173c72285f1052a0a8415580a31e674d147588eb51d7209b4202896c9e5f13f479d4e699d921bfea9185cf8dfe4f642e74e5d805e12ac2dc45cf9e5e391437f82551d6e08a411585cf1e625444255802f00960a8486245cf9c8a1bfc12a86d504521b3c11585cf009639a22e7ceb71c8a1bfc79785cf0daa1b2412a93150b3210f4218843705ea544497283331cba3ccc08a94fe9e673c641508eda9cd300bc732c4ab0b6d173e164898f0b9e39a24c7c04b29e5173e12a93151e66173c2888e6f059a3b822e7c255262a3ccc114822b131e3994255802f0062397409c82cd0af2173c7704e5d9cba0a847374f2f8daa391437f843d0d9e10dc3d0828312da0ccc79785b69cd339a416690c49e673cd47314f2f886e10ec9dc853526ce10340e79512801315e40044ec39d620a7475c46ff9c8a3adc21e8431086e1b247618f2f05ea5454799832f2a22) (ReplayFast.packedGroup 6 0x1f44b64ed9846e123402792e29daf4ac47fc90ed025a412276ac1371ff13b3625484ab0a953b2e07c823e9d930afc3b14e65895a3992763d3bd25553b0e02984d69d8301dc13f4eb98982165a725c6eb1c953ade4b084889d631a8ca544eaf8df608fa756c5d524f93aae4ab84849d5325842454ea7857e1f2a737c0511d5d114e2298e6e9d4b06ec37d823c9d47065c31b4ea18802106274fc27907c53a7643b887b0ec53a6606082da9d2f200440287628c470db43114e958e0a16f2749c2bb05ed3a3e2ee88229d1b0304a6e4e8b89ca199a744c803100e1d8a743c46d2559173627d85cc8b1f151c2c746b3844a4e0219ac6b306693a163d6934c9c7b1e0c71e435b88ee0d6a48dc6f312353a0e3c58d448cb7398c32d4e818c0252ca73fc44f292539f62fc94c69ab304ac6ac4e798dfa500273bc459285539d61af940e89c301bc270403d807a405a501c043216105c60b88a028abb12942ae4e498dfa3922721c46b1c85236622a88d88e5301e439447e9808a4dea3c2c7850fd139ce28b933095db010c5764e7180ea4bba737c6eb27f50bbe02882ee9cdb11dc91b4e698f2a0c1c3e087fe936f08944db4e39889a08d23a0c7091c710bce3c082f2872f0e5c3a041038f06040a731c4ab2a25397e02c90589cbb150485749ff810a27fa72bc05925f13946238922314163942729c47729a5394637e8e49047a21ac0d486649c9f51b416a4e4d846e53840754e4b891a08dc05892729c9311c44574e438df24fd2720c87710f61f7a71fc4450696121271ec4cf0dde533271dc6fd2446282c11e83b9115d38e623e8123049938de45a86f50e3938d60ed93d29c674a8411e4e29847e4f8c0a04d638df606c411e4b978226056a564c6770e410d6e1ad849894ab1c244e3c113245126be38e89ada52e22ba48dc66f247d23f6431944091f3162438f48e9838e11ec1f048d990be2292460c44f08ee524a45bc32f066602c4a0d479b8dde08da3c6c7f709390f1e2eb927c876b117c19e82b5090a10a41da830e85e70144179826e878b0f1c20f83c48eef109c4d7474182da20ea394c52f27490bc63c082f104d5040e02b81028e1b01dc4e346d5a7721c1429a87790cd242bc37385f926e91b4e02287750979196e3bc85292636021426a89fd0b9f1b9c2af91448b1f17b48ba443b80ee1eac9dd43dd8fe203a21cfc07f1e490bb601192d484b714e4a84405d978a05ec5d340318ed212ea008cecb002200c474493d904b6053c37f808500623a2412d814f0dfe4f6403e805c84b7096c78082a71dad096e1568f1a80bb3a2436a86cf0b821f14018843b0da64f643d3805d2522096c156829f1e563a047548ee1094601940978781029e1bfc7378023002600cc05592cf04da09ac1ce839f05923a5442081eb02ca0f4c180810111d223ac47088b912ea235ca7e87412a2a02442b48f1909f24a1212dc03100ba3b347518efd1e02541c153878f1dae137c3c0814f12f61bfc7978e5f11ba004c01980912a0a07ac746405d80ba0abc1568ef880bb549c780403188621b24a8d825b0062053c37f80130eee09b402e8e3b05da3c1c15482931e1a3bd479a87a1080e0f7212dc05d0062053c71d86ff0102096c79a86ff01061b54367807b0b810bb6176805d1c761e843cd858e85db00c40a786ff00261ddc136805d1c760bb479a840707ba163e77988ad1ded0f7621e843700fa0ccc14042ed8eee00c40a786ff002609b4011805d1c76094c21e843708761b4c1f2825b00fa0a0419987c50ec62154420425b84b64a3c773425b85260a5c77c414f80a2173a018c05d029e390471e805d053a390c72988891ca2203c018414f80ba053c36786d304b63b5ca8f932f1d3e224c44486651dbe3b8c3218edf1dca1b3c364881b0f7e4314394851d0e2e38a212dc2a3053e3be412d82ed087a10dc1e99439266d0bb612d8f091e0622b4783425b8f420954a8c88931e09053ea768ee71dae0a3472040119d9620740084031915a3932008cecb1cd20174114822714aa0bb412d87811dd60bac02a87e9002600c413483790022540ca7c8e4b1c9238dc72787690a2a42c4304896b11fa49d44fa936526e238e44188e5107aa07740f381e91235004676582ed0f020bac134837914aa1fa47348eeb00b2015431b80310026014412d805d0d9e1b4c72e814f266e19941ee865b00223a0473f8e751d0639f4a80858f2661196e7548ea51d0a3a9c7568eab0ed24f1c304883126ad004602f80111e763c5c7368e931e7a540409481eb25965482008c0110c863d0c7908e990ed24f1c2c7d26526c900461128ac90b1e3a640088e728b1f017c31b82270b1e3a5474b8e8f1cae54043c693310c0e1c3425080ab12de358c0da88c68b1f00447378e711cc6540499888310cb500460f9805f025202ac0088f191e3a54049b188d901210f7636786d30cca00c4a7c8e491c6e38cc71c8e351ca212849b2860902ca02ac033864311f22e5c45b42ed85da3a220a7cefb00fa053a176c05d1d0e38fc176801300fa39e41ee81270252230473743dd9cd2295402e8e871cba3a8471f8f3b05da021479586410a163b8401b81f300c24d82176ce6914aa01747438e5d1d4238fc77080371e7607cc03086cf0da64cdc7a1866505da0f74469809109f2142c4ff8f2a87bb190c0f980612582)) (q (ReplayFast.packedGroup 6 0x1c1497a54ed824653b2aafc1b3035e359aaaec7f901e60cc2a44d4890661546e3da951a9d6f3adc458555b85825202aacc25704aa0cbaa86c11d2a194ffea4284710dfa4ffa932c6ab24c922ce43888b2aaab17e4345951f8dce13043184f779eee0204196550d8662537c13b802e877711ac37e8e49077608f27bbd50d06653da67bb8f69051e3d9a2cac6ed0fda0f1a1b8d55508aa1f6ca8f812706c6217c1b8925b1ff2551497643718fb60dc4093885f08aa0e8446c88a70b2a03b2976d2ed19a50e861d094b8aaaf022464e555588220dc2858d0b12849554e9f68646aaa3180436b504f8e1249048275425888a122a9fdc70527f54d164888907040116f62de85bb0ac650925cac47b26892e465c88b95005d066e43186eb03353cd637e84712446282c79a554f90d619aaaa6c985132a160435d860eaa47157c2eb85bd1002548aaa3c4291d953b7e76f95471b810dc68138370aa970804aa1c1772945524e37d86732925066e0cd92268853245421450298cfe12cc30786bb0afd0dc63ed885f08aa0dc46838365024e341c6718cd3067e2b5456888a5114e1bb40768d1501823fe47fd881d2a8640a2aa4c2db279624b435f89550b090dc642f8455114a1f9c3ed88a715aa2b440538813103e2074777837110ce225c36386c30f5216daaa2c6ed2a89551e1a2833f1b2155163f688aaaa871f743f38e9d112d550615a82d4a44f1a34913553f80e60272a9ed27d0b2e014c97b553b8d561efc44f5539a5ce004c97b55378aee1fa2a9ac477245154ce373859683ff021c0ff55318e1247c2a97c4f10b6d54b63849232aa530a948c755278bba4992a92cf911efe0a947cd55238bae16f440287630fbe1e0c2cb55218442086434c81e6aa3f0d0c1a48d70aa3b39dc87c43a18742528aa8dc7ab112d530e4c288f30b0a04fc2ab94c2aa33161435d8612aa2b17dc719c6fb1c65541698d8cc0a86b071482e5155aa0a4554a1a8fa8aa0b541414d82a72281544e14790d6aa231774a63550d901a25b4196439588720e5417b5509869a0d0c6e055079f5646441469158a88311441c69440aa0b3e041478f8eaa07006c016819eaa0311dc24b54f9803a09faa7ac7ef104953be06780baa9db202419854cf85520ab41499196a99b3c3482e54c789ce16eaa59c7b5113952ae2eb882890ab17fc43a88551de14cee3f0933aa953157c9fa54938bee38ca79dc4710dfa3ceca42547d8d32199aa36c4ff1f855106171843e87bb0f7417a5439849201ec914542b813a506c0248230a837011c04e540f9e1a0912a00c6c30d8e17029fdc55f0b814fd627293e78e0a16da967d2cf1f394f8e3d5807d05054f66039809d002a04929ddd31300ea02729cfc6fb08e2390c0dd8f3aa72b4e54151829721754e567b4828b1ecd4dd634c92ee91d3071c9ba88e8a7031c24786824d0b7a07149ca537da3363e74151914ca46f1c24124923724514dee15290baa6eb0f943d5828300fa09129b8c86b11654d964ca8904a6c701dc4b653579282240a9a6c67f040949de9898a8ea47f0d4c15d847d24ed0f06339923e862324bc4a08311115a0f029a2c87d03b60f92998c1af07854cae0d48248a5ab50ec96a531b8dfa4aaa98ac3d3287649bc13f948b261702049c652f9802609fa97ad39d0cc54bbea4e926f04fe020433352d5a4de522c2dd52cf9f1a0a3c7ed43c5836621c41e252b188020fd46495029989a0fdc67e502790be52e21b2d4b506c94096495891286cb0d3420983649d330ad474c43658fb64b3c81281270fb64ac495680ed1a2a334c67e80c111b21f9c3e68cd315a22b5423292cb07ea0d941b88e3f203a3a244ab8959103a40a44a08927204e22b416c828f078149de4049276a04b049c3ed92b1255a03b4950845508ca122c4ab8a0b1a2a334c060902506da11e477d8cc11ff239647249281295540963ed92ad254211942458d1519a603044ab8a0b024e03b467e8e431a36217c46c8699204a207444f4f258b8e3c92958c45520b21f6c093836325624b3e1b692cb88aa4af642f88d925731f9c77752b1824e03b467e8d1519a60fd4060901ca55b115482c52a1888a334a827cf0d24511f6e3f788d88fb31fe482747378fb61cdc3ec52978e0a27fa947c863032e0eb293fc7a310fd49963df8552a46f06fc786522185864cd288fc5c7299d42c6a7994aea15f03cc18750659c7e334a82cc7ed0939413e07991f0a09701cc03d821aa08f08441244eb79d6e285a80bc4e50b753d0e0e684ed0ccd3cf62e384b30b053cee910823c9e6b39249f3823c9e631c24404812323e13cbea42927f25753cae0e487409e4b12cc4aa85829e431c148f84ecb8dfa3b2a78ec1c5273d3c6e03980a09ddb039477648cd919a244a78cc36310513c3e0df94369e1b047c97a4f0b8d1e17e49854f0788da08fa08ec12126f9045e08e81169e0b4194a4591889d5f03e42368eae9e07412ca4590d69e0309cc86b4eff84e6338a77ec08105053bee0e387409df348942454ef7a44a08fa77ac46108c634e2745c6951d153bce65681bb18c1045e08b802e9c17324c70581b11a913bc61b888409ddf0ea41d5805504d53bb637782389dd31b442db4ee7a23e431414790da9dc7411c822828f209d0ca69248329087d3b86231845f1a913b7e1a2834b1ae13b76028916e9db7) (q (ReplayFast.packedGroup 6 0x598eb318cc9068a330ab31c34b067e3362b30c6dd0db630ba774cee90cd522ee94284cf11761e0c1d651dfa3be0aa41558fd0a3bf3ecc15691deac931bc476c52ddac92307a1e4c46b25ba0f22b2fd65f193219dc70d565f8cfa19bc64d565d8dba1b6c688439588a20e527d4c6dd0db62e2a42cc45510b222aa4d7c6f5135d3b567d48ed4a99f454c8c6828d1f4d3e6ea678f9b052a0aac7c84f9ba99e3e6c1488fb4acb71bb42cb56598fce1fb426b4f99acb23e641448f88acb30a7c1499146a5c34b84330436f81ae00ba0c5c36f03154f7e3c093dea3030dbc8c0565797aa0d1cb1e50ffa1fe42fab2ac01500260492706c5c91c19594e1cd85b6ac8b1dfc2674ec38efe3b0ab1bd6372c894136097812b1e8d3dce82696531ffe04a47b95653825a04c47a3565180f2593e02580a0ac9b243411e504da09a3f8c09b8f4e85bb1bdc16e823caa4b030465d4ef788c63bda8afd15f2c9e593414782a72a49593e8af82af05325492b26cf830536450a8afd15f2c9a0a2c1519524ac9b465c1468fb4a2bf457c8a482971f15463e0c981851e1943b6876918f051e0a9c7cc518f9f120a6c8a350eda2f63f4414691aa9f533ea47ff81351ee53ea609c813b1e8d3b568768ed51ed53e3e7d49189231e0abc7c74fa9ac9a3ea414c8f9eac9b0a6c14b91b68cb301fc3d486ff09ee19649bb564b851642f2b24cbff067a2fbab19c33f1b7d58a6b199628ac8f266c38f5629ac5235ac1a48bfaac670d34b19479b81b61e6ab22cd310676348ab21d1c920420b4c8a956418dee118cb1fc71f121a08fab1ecd2306922f62b1dc46d29ed58e62e585c91b85508e233942282eb1b140ba563786820d1c68e54c98dee118ca6456358da21702b19c341068e2f92b18c67d185158be340808b0b96148ab16c3450696318ab15c6f30c8d58a61a1833b17d5589e08994d4ac4b007c00981a4ac47044ca6b56218df606ec12055b18abe03742ec89aaa2cb1ba4ad85163a2c622b48b2561f88f62952b0ec2fb00aa50bab0dce5f28e6166e981859aac331a949388220a9331b24a4c8010ac2f13c4335561584f22034198561393160b5ab08c4731cfd271e3848477138d583e1b395d8ab97072c13b83e6a8b74c0c9f482309de7516c1c24e0b9de6382aaafc4d30c6d39f63758e7c85db572c17687629de7557c779560d8dd618cab05c0df031a08c2acac45f2b2941267fc8f6b02524122b04c20d0491581e012801f024920f6920883c85db0bb40148124ac0b0ddc21f56038fea216c4524f4ba0323d2c14d9022ac030d9ca1fc469287d57fe13e83e6abc7528c0c195e329ad57f61118cc0abf71ba431855f9a8b60b62917d22f1c854cae384932a9ddb115c77655f79cee575a459c46b116557d607c8e28abe724dc1c24ecb88de3b2a780c3f11e0157c623c959cabdf097486955eda7d651cc45255eb889e56ee23995baabd3113ca3255e7861a4642af2c4430711578ea708116abc3110c24555df90ea17fc33054359e1a50d401755dd8f5220f20a1c5c70285576e0bd94bcabb30ad422388beabaf1134181533186ce0fcc99855d5926e0e22ae9c015004a068aae8d4a329c2068a926c0f32499573e1b39548936f1c2411292490dde26dc2af9243209d1e3622c878caa571164a9555cd88b210faacac3ef2b29572e013802102490f0e1f983c2a7e7119c9f955c98fde55fc452556788e2559aae3c367070d4e5e36193969d6f119475b52df88d622cc43881b325bd3cbe9118a0b1e5d57160d4874091671be445955c3905a16b441255c190ba4912adfc17b1a3156f634c887d113956ee2058494a8cb1ba4a3255b983665692adbc68d263956d63f688a2ab6721749135483a906253a3f9c6ed0fe552ae3f694aaab1f2174ac7524d835221ac3fc924c8fe71fcc42d88a28e6b1bb424e88a70fc61fcc39a553d8dda1fb42af953cab532174ad455b190ba228aad7c42b245156b69128ea4ab571a9431855a98d4a227aad3c45f1c7d5696235887125be390aad1c3d7065956863bd826cab3f214c96c559da446282c79a84391e5d566e43e81cf26b64b94a3e5599839e565e382931eab2b565447a54ab901252aaacad4e30909564e430889eab23117c2444f2f88e23cba752c4691d49563e3528898ab1b28347db558b854e4792a1fc1bb0df60f0ca1f823c89270d5c2495589ab1237641fd8dfeab130fc41fa8de2ab0b005c00f809cab030fc48cd557f85f60bdc0289268aa27009c00c80e8a1ff544c87f5557895e12a4318436586ca4bb63ed9064a4ef0a3c801506586da101c965437188aa0e8424b436586e2092c42f958124b655fc1b284550fb6551497692b124ee3b84832895724463304626931b19f949de9588ffb024e555cac28f4724ee3fcaac3c87909e21ebaac2cd53193a06bc6ff5581a04e5602abfc37128ef11d4425484f88ea0d5c933484b88aa51da1b2d57f06ca52d46834739909e1ce4425558388aa5142ac0c1270fb64ab4076557f86e255f623a8e7eaaf7111416b55798e124902abbc44505b555d61d58055075155ce00e801301d555c637e8471047955be22a88690dd222aa71dc4711c7555b60239174a57711c495d556b8bba1edc273854eaad31aac2aa55678912489498d52b1a56237fc1fc8c9caacb20248f8556381d608e2ab0c4e525eb) (ReplayFast.packedGroup 6 0x394c1b143ad875a18dc37f843b1c8213e42879219213a45f485c837f0c1a375221dd1c5053a43121ecc6ff240647b4287920885f7096c27c96c9110e208417d804b07b25ad432c829d08750f6612d82fb008e208440d804b05f2221c00c801b2d920f642ce86588877472c8e084fd237d0f663dd879d102a208440d96c911124ee42d58875066217942d187630f9610d421784952c524644145915885f713e441096c9110e10ec450425b8f761e7427c888707b20bec417882111025b2412d88a1914223f4b5a8e410a2e46b414991ca9c83468414891be91fb47b428b920891432084b648fc91f560a44b5a8f9c905f20bc7e08fd90a1e3f3a417c82f0a3a145c8fa482fa3fa144c90942fb910e1e7444087bb2d920f6412d82fb1fb2482432d829723590bee27c87bb110e1e7444096c907b2096c17d851d105e1eec26996c90bae0aa48e2482fad922084901865b052e46a217dc7bb09aa134c37396c91f92196c7ce82fb1042207493e96cb08a30a2c7c642fb8cb63e74b6482911f55096e27c843b0952135426986050ad22284281850b1fc23f3c2c6825b104220547a68fdd1f563f7c168876d0f821f5c4ef89f5053a3e3412995a104d60de4228884d05f620bc76448a19fb2141c2eb9212887710ec7ec850123f910ee27e850b1f810f6644383d9087644ac3f8c4fd22251bfe37f91fd09f6484a37fc4d90a065b1a32cd6b122f91676145829d1f2e463221dc3d9110e10ec88e87290fe110ee1ec8881110e10ec8f69209241e40d43b8850f0c0e00fcb638821103620548e0920b241a4dbc2be96bd13c110ee4ea879d09f201e42f280a32772589c43e887509562224440843b0dfe167408a85b3014e11fc414865910cd1fc689591130a1e449232cc659114249222cec43b0bca057221dc5e5103a205c0a5939711450f663dd84f92d92135426986e708760f642ce85ed0fe24f84720927d103a0a7447e47f18fe256c22cec7bb09a61354b6489d522ea02948d1859d27c20a2c720459dad921b9c44387f105160a4472091c12b4220842ce43d989f210ec1ec48fda3823c2436a43d98b1a1eec26984a90f3a5b2447e815101ba0f649f08e41053a0a2c8c84e419dca1b548bc48fd93aa45d48d1828b052245e4b6591c0887710ec47e85030b1a449247ec887225510ee27c87bb09a6135437396c9110e10ec47e8e41103a49f2720c8872d9210ec79c91ca87b3095403b936307b221dc7208e8910513ce67a08291053a46b48b8917c91fb20842c791cb052246b221dc4f90a065b3479c96c92da2431421d91a911fa5b3c14891c4ada30a2c14e91a9238a01dc8ba835907b15b3e26c814b277d23f63dd84d309aa1b9cb648887014a0a4414591c5218a2074ad0859d8b3a1b4447e56cd8f76175c26956cb85d2397a76ec2e91db94b463cc92d0ad93222488254fb8afa00fca7d936ead8f47d427e9202ad8b145c8a856c3a17e435c1468f6cad83011413256b3ad663f62b12c9f50e7142e6904929b26be42e41db91ac9f5b591ca2643e1885610b494d89ff07c13e5e8d184fd23413e561458f969f273eb427e8fae9f0f3e5427e8f929f0b3e1427e8f86a92b5894a4a56bf8b8a4312b5ed283097d5aee23589ad8dea26b2b5cc6e70c615ade0ab80a6ad6b27fc43e935ea4a7181c92956b3a2fa0a8c8f056b1a2f213f48b956af889e2292b56c6db0de652f4b55d3830e355aa60d7846905b956e620a953aa5670d9cadc45db8bb64acaa0ec36d080a5072b53c44f20b15a961f78486ac37586c12e90c4acdf1b6c5e7966f2d471fb48b247e38fc615829f1c07d25153b0e76185baa7a74f8c9e956a188de26bab10c26704d2004c3a5896ca9eb0d74a7a4eb18dd63ac2b01c4592c0555b62349620aab70544ab65221889a5402787c1871e1d0d6e225835a9267046caad480b901648821dac93307692536233894c916f556445b4e4f888e393aa62c6fd2989514e22394528f2f01ec3cb49ef894227baa43c083290d5a7e3378d5cad3b344c3378d10ad375a6c707867d19295a6e340867b19315a662358daead2f3e64a67569590fa1982b49c46f15b54a6637a92990e39594e3829652ad234e8c5c1866f16fd5a3e5c18b51273e2bbab46c6ab0d3213da947c413251d5a2e00e801301dd4e8e33a867b1739460612a93a2830b06148c04fa59f4a0a348c556898f06135ab43c0f92c755a162318d62ad0727fc2dd4f0781f23c1ab33c47f087d58d63828662a09b1b2cb1a5049810613da7a7d049209a3d3c09a8fe29d873a5427b45938b263b0ab18c5651d294ceeb339630a3bf1a0433d85c519490f7e1ef8660858b0b143e551d99f5a13fc7d751d5a3aa14048ec51b5a3be471c7d382af23690afe3b182bf26755a0637a92a8acd73ef4b358fd0acff1d2c27b567d8da21b1c31a5647ac8e28524d6c9ad0e3d4f4e1ef93d3293959ee219842b075159e6a1d81d705050e6e1cd85c081d7009400b80eaacef0a2414f8f9685ef094c17b56758de222aab39c6ab0aa559c623289ca8bfb17242e58d08831717f40c5566f8dba2f32ab7c7ef2add58c6b188bb4aa5f290c2e28a3e9f371c14a974f8f9f363e3ab36c6f50e3d0bde12b82f6acd713fc7e256698dba1b6c70a56578dba1b6c6e4563dac7a0d34b2b56678d0219ec5dc56658cfa38828c0c6012301))))) (q (q (q (ReplayFast.packedGroup 6 0x44220d2c02d003612a425781a5033a217437495aaa06f1fbca474e938fde3a4a777c85f1ddd408623b884a9fc305dc9e44449895212bcb0644038892100a7ecc85f1faf11541d54fc3a3b2143428c91d08c6712a425786e90c653ee611286f12481100e1b6840307553ece2f291249f471efc416400f8956447400784ff22613e8623792989f27297456681b115293e267be828d21c93e1e89591130c1242027c2d3952d85391638e871f205a5a425d2c5c90e3d1bfe37a86fe96ef17c47f04b158bba40da4f1c4ad095252b24b6c6e3095a12bc113896c8fab0a8414491aa85f30be44f187d509f2008c00d8b15082a5adc0504b158046006c05147f188ee4f1217cd4170fe20be45bb867b1f962daa4f6c361260d23b61b080a6919327b447681008fe30be43ea84f90956008c00d84a913c602840ab88c9162a1fc45d284fd21fa120c8754ba5a1f6120c8744b1589f21f540119369003645dc05082f9095612a444788890be618dc3338ba48fe30be425584a90fe24472502c7030dca1cb2464ca050956232428a9118940b12a427e85092219278e17c89e3095613f4287911493c712ac25482f92212140c883496d8e061b5a3b9cb6509662daa17cc75100360be413687db04d50be625591170036008c27c87d5014212a43b982f91f0a055c8e384ff23790be63b9801b004613e43ea80a10eb212b425489e312da13e400d80230faa028425493a502ae206c2f682f9204246f47c491c893c713e43b9801b00461f5405089e3274a055c40d964293c71f5427c8759004612b4254896d92da052c40b8ec292db470c27d91bc8ee71dcc4f1881b12d9278e254912709fe442a3b9c33900461f5427c84ad0952278c7c293a505f21dcc7c391f7242a40f42be925516291dce25584a9140a13fc3b982d123f128168bd82cf2429278e4f1881512db006c01187d509f2028c3ac84ab0952391427d8a051f260a24206896d233d39163ac8023218a0a2414e91a51c8a476a7c9d16b053a474a7c4c57d16293e1e27f82a122d53e167c291ef09fe48427c2c50509f647da4f1c3391052006c01187d509f2179405047d5a21e1f54285913c919312ac25491068fab3f0c3a8802d003612a47e58f851f7a45e440d8821102a518c46c8fd31f4e3f5413681a50ede1f047c48f5d059e1f544f188c92d820a741c18fb3111e3f5a7c2c4ab09523f0c3a8801b1f72206c4108f8711b209b44478f851f263e8c27e829d1f413e8e14e8fa29f7312ac2548fb909fa14247df4f87a82e3f2c5d28fc30eb21d442558023003612a4257881b11b2228c13686c31f0a19847ec888912da3e4c1458f869f9721748ac4fc39f863f2a8bcc4ab095259aa8acc4a9095e57ea5d2d3a3174a19c45d04fb99f7214547e3513d895212ac28b9106a21f12ac2548f75a216445c2808f749f9712ac254910f1f7a3f1427d8fcaa21f12ac254910f0a0e144c8f4510f895612a48f7850123fd42e625584a90f7e1aac04d8550a14b12bc37a846b0e3e26f45058e43115e2b34435869926193f6625584af2d29399623e922884b71c04732400f895644747ec84f9093e008c00d850109fa44948958f7d04b62234449913f227a44143b88831102a206c05080a3262e44e489a814d03d242b48298067077219140074fc9895612a488984fb22393f0e7e484ab09523f0a83ec51928d93f0e7e18fb90a063eea7e1c50f09fa3f0a7e4c5171f913b4e76991249d9b1efc2ee8ecca06b177c819c4ab095a1c2408985b8a05b170c7644fe18f7e152a7efca270b922bca7eec4ab247a03cc08992bb15dd3b4e76987250e4e49027ecc4a922253f2625584a90a3a142c8f34fc18bce3b3225fc7bf01410f3e30684be81ff03fc288908c87970f3c1e5415382a6506a7d5c07726d13e7622694669f2f1c0c3964f4d8b26040c11c48a18ede2282320c641214a190c88d46418c8218fc8554f419e8241d4303907c9e83182c304910e9e731a9431b40dda50a037472f496789f6259ca9b44bd808a12f2417c6e3105d398e02c8e6329d5351610b80a2897312e493189d31a89263e03a898e9e1314bc0ab96508b9b01ac09685cc939f0f444e74ee580d64dfa450c03f114100064e989d124c64b040004ec98f7e3b3275ac1f519413906ac281a29bab224424b49e580aa4e2a4d4c1570149248649082748cab4d7c32a89fe91fb12acaee48a18afa12ea426c8790cc112e63b686070aee12e2417c44f114d1dce3b984ff0a1240c23b9d02d0a2a40ca39ec0772c9d1bfe45a944c89bf1134118400189f615dc3b784df000212ea32ec7c105a61f5a32ccf69054e0a6c85d463b80923ad22d1c4392b45106e225835d09310c4e245841b0625167623186f72551114622a86e328a110ee381847704910f660d792ab07e64d12132c55f13c90106020877304c90eb665086410e7a1a1442689f113510bee03a80490c75096e27c87bb11021e74443825b0036004c00c82fb00ae01341d696b5050625b41ec8e9d1036205416185610f9659f494943adad92096c17d804d111201641d643d987b210ec9048507242510ee285851d24050f667ec8fcf0a063f221d6d37d052e114217dc25b0032006c3dd879d09f25b244448881110e0bec417804900960f649dc96b510ea21f432e8e97057e16f43b183ad02962074052880b2caa) (ReplayFast.packedGroup 6 0x1d440168023089e496c20484151cfe230421995211dde0692517c11506611ef63df882a8ee7008c00d80a08a9b12ac2548fce82c75a9c09284ab02c61ccc3b9844f0742229c446854c8ee71c9456a81630f7a16d41b087728f7b1ef48908163145e20741d08abb05f229fe44980a6945f058c011801b0ee60d841d080a123b62aea3dec7cd024a12ac399948e82c7058c1b087bc905f1dbca7d47bd8f7e1dce092882a892b224c24a4725824a505c25584ad0e4a1c9c3de4725824a096c417844f282e1c9492084371ba916b686296771f49049609283cda6122b521c8d48511621be457e426fa286453c1498f828423462414791b6824b1fe490a826f024a08445bb8313156900a6016801b0052116c3789027234251940d1956284231dcc89e412590120e843b9826f0b5a48542548125148657a45248163207a28fa092d2150ee600a400d80e90b5a12ac0118211024a48f476b8813291d084623b870904920f341c8821128fd153617c8aba879b0be455d847704920e443b985ad095612a4566854d2c12029a1c8c77304de1bd42d692150956008c014839107422ddc4278125247a523c4098aac872311dc113875f005a1d84014841b089e213c9338497058e204c384843f2d5e09241c883cd06ed1dce2d69033242a16b437a826f0ee629fc45a8adb06c228bc556c44f074257a4add950315c22ab42088fd908661252570c66d05f23b245bf867d14f52ab638d89bd244629745708aad158d2b8657092ab166d2ab60bd8a9507b22ab256dc02d156a2a8622d8b3e94ff09bc5944a13a04e57423b9d2150ee622d45098b7728b23ea23b9c5ad101209bc90a87f9005a008c00d802913da42e455a845b28c6496c40991810ee528be5bb83a11721284e2d69033101209bc37a87f92c8e5214b4988b08ee71d4400d84a901b208d41358fa9218a0c4c25791bb05124672257c77316bd0c4e45a967084df16b4189903304de48543fc84af14262de457982f9290a11c43368a152532245436d91fd16ee2e2c382845b171e358c11a8a7e942712bc404831304de1bd42d687f909561b742e28aef280a521494c8a150cda24547ee823f047a03cc0d492f52d222174aab44af84de16b490a87f9101212bc5798adb0dba483a257c26f0dea16b490a87f9095612b425484af290a11c450a8915047e03cc2dc8705241a4a6436e86db16ee2e3c5c58d631d610c4e13785ad242a1fe42da831314861b74404920f145d0c4e13786f50b5a48543fc84ab095a17244048b2f08de22c45098a15142e24c448a89611d963f7c38485b901e62a845b2834506252a862e4921510122cbc3fc826f0dea11bc4588a15122a3b2c7ef87090b6a16b4550844d08ee092424c8acd8956008c00d84a9102e153c2a5820f01392a862e49215158109be2d6921504de058c2dad52f0b92172c5bc41638956008c00d84a91d921efc0b1854e84df22d42d692150ea212ac00d84a915420e845b294631f72468481385c5101e16d43828b0d04de2cf45af854f04ba000a550d215158247d42d688b5156a4c1c3ac802d0046006c3b080290b8a40cc55d8ec90d2a57ac404918103be3e4c43f8acd155a42d455051f5916a204c1b09463156923b620788ec9f9f47d490185011f9d2ca689285ad8b5a48544089293244a170c3fc96711652272a949d46316ed492622593fd083548962d6881128c63d3a88cc8b516bd3d3e45a8ab48b5b20644089215003600a41d085dd0bca16b407480a72d5e008c00d80a111223d3c88c52198692097480752158bae2e1a908c0f327fd39960888e64a41f11bc94c920d8cda3b22594c46f10122ca287ec4ad095243f2314d4b90c52528a905c46109154826490897a9d633ac453f50a5a14a2ab22ccc4ad09521bbc0728598a4031134a0350fd8dde43f28ffd685244a53c28fec6d916ee089492045718ae21a0a007c4a9001e444a8fcc6db158d476e25584a923b63f3427f8fbb8a1a3eea8edc4ab0952479c83e9200a27b116c8d0913ca2f312ac25486ab0f7e152c2f391788c7300b400d84a9095e1ba442e8638a3b326244e14b3fa04e2cfa8eac677121a5a1289ed0592279474e1a394248b13162424451c98182402a8e1c6d913c62dda5c8c6dd17222d928dec82122bd46aea68871aa34b05ec1ec511985f2446451f490d921a1c6a837c25d20dd2dde36e8ac096a311b4afa4b3fa8ca57421d0d4b91086518c3f796a70de2116c01494a31f3a39340bb836124ce029caeb845d08e60fb41d0889105f22ddc5888b2b16a22cfc5778447056a0d9c11193cc96ef12ac2548b769d47218c3528ea2889306443528448a3471c247dc51a18fde518a5d0c7ed28c52d36378845b28c641645d04ad5969a2b5231cd2af033a18e28cfc4590fde22928c8c459282145ee2308484969b528c8138b4d0036116c016946503453f0612e8347229d2e462f68b878dda278a5a6cb87169a409c56a4b8797220be45c390b90f7e3f0456a917980521bc422d9127a8c62e863f78e4c9723449c42e8ba106f21d440168023003612a401486ab112222345c38ad508b6518c82c87ef172209bc259910d21820a9487d513d8de200a47265127a9722b5288cc7bf2a153f0e33f808f04093ed67e191d51f69445e4ac8e3ea21f12b425486ef0bda43f606d8598a1d70d84a06503d8966)) (q (ReplayFast.packedGroup 6 0x1f7a3cbc00f24e51dce00793328197003c0654763801e1e5a31dc00f25ad18ce0078856834f003c0d345e9801e1d8a017c00f005d16d61ac83308b33157c942414d829a3c6a2aec0552115090e040824307b649e22a6c04b04d912be2578f7109fa3dba257c5170a16441a256c3ef2b2112ae1a880a089530fdcab3449f80ee4daa224c7a126c510160a89326879b05bc921842b09190e461fe91fe86df526421f42f989e24e3216cc25d05b1033600780cd06dd034e00780d324950bb6007863b005e03240ce402dacbe00b20b1c00f0f02543a057c81b114900b670e8e1f0ce63272014c5df0aa9006e1fd8347083100462029186801f006c016895700222b5400786db171617a47d491f9149202bc58c85d50b31003e007801b0d5600b44de801115aa00a445a86f515d1006e01689bd0036004456a8029116a1bd40078abb08922dfc36d871f16ee3752016c00f005a1aac766402d8956003c014801115aa282c37f886b2446058c39181a928fa119401686f5047e03cc45a801b2d1e2aec206844916fe1b6c6ea89c912c22c3451f8ecb015e2cac58883532be1058e00d802d15de2a5400790b922f102fe106889c803700b400782f90d4a006c05f8a95005a2be40088ad50952443c57985c50966179488440bf803600a40088ad5017e26f423292230dea058a092c40d2be102fe00782f90d4a1a64336801115aa00a445a86f51baa1c8436c8fa90b86278a057c02908ca004456a88b500470d2ca12401b89f2004456a801b0b862e1c2da401b801e0be435286990cda004456a8029116a00b439089bd137e270c505899512fe1bfc435801b15f22bf451386db0bee390c572840d004613e40088ad5005222d42eb87730a99008e57984b30c1e210c04685250f62225a00dc01115aa00a445a82f90cda1c844de8a0b2446003c352869908ca1bd4111823f0e4602bc76580f500361b6c05f401b835200a40088ad50dfe21ac00782f90d4a1a6427c88b50956008c00d8b9d05da2ccc322840d230e02845a3808d07f63eba05fc06701e6004456a8029116a00b400782f90d3211943368721137a282c1c886ff0f2626fc4ca89850dea0494255849f079a286c2dd85d7171e12cc25689810afe16040b487c1017e1ffc4f488bc895b1e4c35d87c30c22183c3ff81651062279c99e88b90eda00ec2c143cd80222b5401488b5005a003c17c869908ca19b439089bd14160e4437f87930dea12ac25485f70c8a1a0c3e187ff13ce157425991ec815f0be4336801115aa00a445a8721137a1194911802d0dea08fc391806701e6088c50583910dfe1e4c4e1897f137e265409284ab093e28645248a4f0db617dc43681b70c8a16ec34185d70f8602bc52184b30a42148c308860f0ece00d43f54163965e08fa016c02d044e1ba4abc402d879a049425684ab0e1216dc2e1800f246600a445a91a323f24294007402982c600a45af802d156900a601490b9001d00b60b180290c662dac27c82f90cda00b456a86db221e518c378845b2946496c4538b65095e1f340bb80bd108617142c186190e03265c4c34029a27a00a2319c449001d00b6354800e8053058c55a400f82c6003c0088ad500523d3a008c7010dc6490421888a90f9a0042007c00f15aa505c769800f15aa04945bc400f801e19b40148a5d0cfa18cc563400f801e058c56d400f805a003c0148a24805b119437a802d15360d2c2229425254e257c4cd87210b8600a48e14a9b953600a622d800f20b200a2016c34d08ca1bd43ed802d254e110c8d08aa6805b00b400d886923f23ea40d18eec90d311643f792a28c6700b400d863322b221a40ce4ae9a05a1c7a53dc2bb06a20cca53bc44314ed23e624486dd11f129de1fe848892db1f34a31472788fa4fba31cc96108f253c41f6959c8a9f532498083072531096e3838e64801f096c56a854f001e058c0168a131e9d153e2a782f90c5218e2007c00f0a9d096e2a782f90bc60494393825a8a9f058c092802d0046153c56a94170d4e1a4434e866d16be29ec5c18b7f0bee25b457781df08c606c471990a9115a42b22a7c1630a9e2d7c81a816315d211c453b8125095600b401184ad0bbe4fd42dd81df16de309c07986770362358ca7b90a72152244445686a11196246c5b5454f9722153c5778163223229ec09284ab005a008c25685e50b6e1c140ef8b83036242b22a7c8b50956177c25487bf16aa153a5c8c7091721375638e866d1c89309e5c585e99f5217a48fc4b91a06a3ee455d4b8b8d423f2a2f4c5e921f92de62e1825a801f3f240074b77824a12ac25685c327cd2d562f88125095616ec0a5920d105615248954b3fa08e540259ed0672bce473259bd0e3226e0c348284b2f81e62c3609284ab03491d4623b841a82c7058c1ae87510036029c208826d0fde4922560c0d905e91c962f887bc87431bd45d241a58bca16ea0b1cb0d0742289454d96a7158203043928ad50dea069452e8b7702c6170caf48ac70cfa5374594c8f70e352c362f2816295c311c46b14acda59e0a3415391b08ec33e24869417182e210fa3afc2af054a3e32108cc2704220a741508289232d0846108828b2a511d663df889c85db2e747218b54834b23040d287590ebe1d843a8930706ae0bb40b1881f024a12aca00948e955b088c2389546834b058c983815502ae) (q (ReplayFast.packedGroup 6 0x2c6e2349330960b1034ade40b38bb2173c059822b045213cc066802f09964afa580c85d1e152b66382956495af118c0114ac1a5ca0f9a466c33f11992ade9478e5f1d452aa62c4871c865b0ce419682f788b20bda54bc42b14a90fae22b8ac0865b095419c869b16122e041a08a2916022adc56b83eb152e0cb4554847907ea2c12554cad929e12a5e54b94b515510cb612a825706590fae34d8b0908ca2b5c530840107d50cb6197832d0ff248421f5ceed16361bf412a82591d9a559c7228b05035221f41f54eeda3fe3b3654b902715513b2695d830729093a5e12a90e504a6434c182830d21f2414c0a5828d1ef92a5e2228a969d270954129826f05120a7c7c84e598cde545217ec3ef06ce579217bc7ef05ed039e0738ba101ce116c3788127004e449a074d23521c5039e12980e905fa039c25fcecd097d039e074825305fa049c00c802701ce165225fc253024e006401380e71fea09547fb8021051a0a3c7a384bf20052af612e8ff485fb116474940e9824e3b2417e80e9013e165454b8abd153a0cfc5688ab10b921b741eec445169d0bf612b825308b21fbc17e40e9824e006412b8259004e113cb538eb907ba03a434d8ecd1cb210fc2488e969daf09541298ff524ee3fda75cd6a7089e1bc481b8e4c9cdb11146ea4b9996ce19ec5ad4b4f88ca2e6259acb4f16720fd459a4b99916a5a025c0c34d06922c221f5c47907d52dee8008ffd0a2a400a349c693283e0724a6a85ab0ccd2d0e408881f0661027e228809e919b2cf407c88cc964b095412990e1219a0a3c8964b23841a085c3324b03881a566a57ac66f05b92b8e1af815c95b3255c9118a0b15b10b460899396859f39b480282d11fea0b3c7fc4add867a121256cd2bb2aba521255bc25504ae11f455b4aa9888611145814aa38dea22c2533c67d15b5296637882328d372bd434d842b04b2094c20894788d372bd423a847308ee1a6c56b8add15c62b6412a8253067609cc12e91408d37296457a84750d362c04983847308ea2c945918a67035e2a8c4879570954711cc23a8b2507e60d9c2238937071205dca518a9c8d372bd42398aa9260e00acaf495d115ea117454b869b15452aa601595e9260e57445544b3d8dee3c1a548c7f9167a0c1c182906294b3210ca5c8af508ea11cc23b845d152e2a8c5488aa9153a1a6e1b382232bb2243c983931b14b1176e34d85da965f179c75c4af584ae0964227836e956f04441964a819702451a522cf9f051a46223adc38316851a9e447865887bb112c00c825704a6009c1ae83dd05ed12be2578f748cb319647b490df051a4322348c871287d17be2f787bc8bc721c41e1409fa82a027a27bc6fb03622cba04fd4170d3a1a9c01586a92ba2027c55b41df81123d4204fd4170d5200ac34e95d10d4e0064010809f03be1d6c34884f70ea613540d18a5904a62a8c0bd85e320ee140483a45e39eb23d5c7a984ff1ebe224c4468f5506fe3d820efd4170d3a00ac34880190d52068c35386e30042094c5408b4316f6077c57a80b716ce0ff42f1809f148a022c7bc88911ed9077e5cc8a81004200ac371823b0362077c2f18b7b15020064010809f148a022c7b24ed381164d32766ca9701822af2764c019004e039c3c69512969f0fc41fd8b4e9d63073c9ad4ead917e53fa74ec6610cc621ac0d494429d270d4c7494e4b84b2095c112845b087d125e24b8e4a9d2f09541298ff51fee0a2c7fd4e899dee1062736c2d121960b3487942d185a60b4485e4e4b84aa094c616d0bf21ae0a24873449784aa094cb2590d487870d9c1e1443b8d8e1f2a041c07b010648f20a0c14111ee1c7a0b8c365185902de23b8703287210ec7368227089e52449338497016e05c2722d3bd04791aee2c086bb0c21375623183451df23c1a613c2c30fc52e762ec927c972319d45c7c5cb0e412e2e36e85c90b392e1e0d8867705b92e0e089905c96ff11f4088824496f31b7c8144b77a5ea16ec0d487f91e752dbe19e92c296d7512c4c04b658cee1c725afc709245250e44f147f78de62b6a0e9c60103a61992072c55f08b61bc43fb924501ca3ab471e9254936f11dc4db4b55916a29da588d4bd1622358a595c8b5165529ee272963486a319bc2fb871b2706184a0b1c2bb14f60d44196924702c60bd25a3c2bb019e046ca4048c991921ffa599c63525fa18c2597c463268a08f2595c465135d2c660d894929623265c488483f87a23b023cec79d107e17a204ac099012a00ba586c87d039e51f257ec78f0ed213fc3d94af985a2031a579c0b1009e003a3f2d229085608da3d1c4592a56580c45487e50bd1069e3d188a90f8a069a25ec7750c1212f2577c7c50f4a17a2574d12320a204c47bd4ae59cae431256dc6db0e392b562fb86f30c912b1e0e081cb01992aee37b964d0e352ad63d3831d07960a02007c00f24550afe00782be90b3003c42c4aa7801e463a54dc00f2c312a56007943494bb003c78e4a4f801e533239ac00f0e69292600795e29487003ca864a3f801e548a513c00f270116f600785bc944b003c74b4a1b801e503a50cc00f246d0476007811c93cf003c7864117801e045a194c00f0651278e0078e4a916f003c45b4987801e543a3f0c00f0fc122f60078e8890cf003c74e41d9801e076242bc00f24e120c600794b68fd7003c43347df801e) (ReplayFast.packedGroup 6 0x94418a911b0f1e0eb431e80dd2252142427084da81bb0374828825100e614e486880590076162c89743ad807644bc29c90d100b2094406e905100e60eb42c5c53f0a0f0aac3eb44e192f2276482a913b0936162a1d6c03b225e09441d6853b22460c5488d91290a121e3c06e90510a72434402c858d093644ec3b387b313a24b0427090ab151e08344e785068b1b44bc2c5c2ab22050eb629c90d1274e4a1437393c10a7243449d38605062a446c01d912f2252142406e905104a201cc3c380590c3e44ec3b3889b22ee09b405190ab06f207a41d6431584a214e4868878700b20374828803b1d9e14ac33492850b1616c431583151135162e3c38ecf0cd214ac94286e70c3509461288f7a8a7300ec150912e81bb00ec89780dd0a3b0a8486840dd8f0e01640798339007644bc76782511ef6147403b8e63064a446c3d3806b226e037427c937f096225d480489e9029e39a489940dda50a1cf406e946a8a3b00ec8978507852a438a18ac07922ee09ac1369651031618ec1cc8e7484a300ec156912e8303173c4ff403b9d9e094487b803b22361b547bd8fa91d9e1b547bd808513fa147201dc25121ee0604828907f062a448c2c68539201200ec2838e5d250a3dec28ec29f21a1141e2c69009015604ac2b4858b22662be446f88c5102a39a489b431583024144035825121ee1de483f85c302660c542e98507009a397426a85690c0a1474871828921a24f842a6880f05920de4431913322761ce439b89dd13e5147672e804d0a39141e83f825121ee0604828806b0266174c7bd85070526438c38688930f830aa4881470d830209442e1815f1ef643dc828813320fe3b3c89481f9053e2ed4868821b00b24d022e9c4d91d9e13e42a0853d1ef644a401a829303f2438c04888d3258213743208081265e4e84881829d21a10c560c085c306291476386917502ba45d403b87a104aa4d8c051840d158e0872128c1811d9e208412885d31ef5094683f818104a220848919051006a04c428e911b0a0e224c88188171f061e5696691368a3b3b3c3cf889322060a5c15190e329d24342128c18120a241fc76791290a3a3dec36a804d0a82397440b911b226e128c03587950eda16342c781572012438c050803b0156094403a90ab0c820594503476d9d9e174e36a93be8a3b44a40c0907f006a07e4410905100be021c8918ae90a3a024446b89910ba61c5c89f462580be024446992c125a64b348719329226d1666828805f010e0214410911b0c822ba42859360842b004c043912920a23b748048129042a199c3208bbb1042056a10acedd1dd614a49cc8821274e16644d54181a0fe085403d807300fe01f48558f7b2236438c0f58165006a3dd4868829321ee06048948f550a163e344b892d08303004cad0837922de0b2477591330a7a4c949d39285102e44ec3028569226e1db40c0934913ba23ea10acf9321a2016410a91290a7a4e9c942862522761f0487b8ecf2742438c44989df8522440a3ebcd4522051f062b486051dd6205c8b795a1226644dc16483790eda1f043eb962513bd08567678f9321a227f488d93a121c641fc7d28f7b006a07e42858faf21ee08547c6cedd2012018c04881371f1927f602c852913fa4e642e793a69f5f3e4c8688fa51ef63b3c9d08fa98526438a7d2c66d00b21504051854d274e104c43188989f273dd48718f93268e43dc7d2829f1ef601340504fa5a68e43dc2a08f909f2704549f14f91853e3dea7c6c82122453da67b491029eeb0a2487b891f1ee93e2640e91329f0707f40fb9129265a41fa48fc0730296247a7bac28d1ef5186e30d93769ee3224c8814f6d8a2e3da644991289ecb223489d4f07855e3dea741d3d7226e1e2c88182a521a22bac8998e830a7e14cc2a291112236448c000c00115f93a0e15290d115d644cc27c93d7226e1ffc29d96cb1cbe3a0c89190090592274c2bd89db1e0d1ffe89487b109f244443ff911b0a961e3c0ab8f5921c64f5c89b8f6522060a948688aeb22663a0c4e989d124c64b044b1874320fe263c8554f65a7ae44dc3c78f65009241fc4b1896525821d0c17090ab20a20c6c41f4f6593ae2a3c0f4821321563284304907e9ec301dc025933e9eb31e3c147829921a2440c0258aeb09362a3c899913b2156181c3a18ca112e607bc931907f11420e7480482e914191ffe27c852f22461ffc8718791051e0a64868910315d6126c89984b922751ffe03c876927ae4b9489b83010f1603fc3d9900913a627444dd9263118a258c3ff907f0f82084c8999103029e3d5e15290d09eab01ec03f86409ea721dc1ba83e49e9f1ba442e91650fce1f744538895085a1ed496c85e884cb17ec1324f1d8f76564a78dc45b2ce9078e00b801303c53c3602592c882c711e4216837306ea032c0b14f0b89ca4d52521c47914853bb619e8eec9d270ce47494b2f8dce2cba56ac66f15a90e462218390879f010c1e74f078eca4d2277cc51120f9168e21985a29def0fcc9594ecd86563b32743c6f71d0d176e37085da8f3b09643ce4eb1881a3ac2772c6e92b65263e024898e83a71c1c0e9477b8a92127a282c5051dc901061c180408a9b1dec2a6431188d60c421dac95f07693bbe113904e9487556452145bd8e0a16f2776c46121613b363d39678857f289415f4ea3888656525c0c0c1223d)))) (q (q (ReplayFast.packedGroup 6 0x1dd43d0936300ee00dc83f932f22064f7488d84fb00e6083c894803b140501ce4dd8072808b00d488884fb15da00ee4b2829d258243dc17093d7226d00de3d08255006a3b3c01b863d008a00ec7bd877b00ee4d8c02493b922524a2c23c864102d6081c4c78e7107ae00bc3b1922905821b2c36186cd087e02ec11682ed074a03c201dc045224600d48888ecf010e00e428980752156018401d90d1271e15741d3910300fa44ec0f88ae90ee2024446a9263097615dc2bc9133029e402201dc04522460a8c01d910280eb1e8403a4045806e1e840228f7b02fe150c29681fd225105fe0228f7b042a44a412190d1271e05fa121c2a31ee108560228f7b006e18f44ff87a103fb190403ad32f00ea3bf2022c0370c7a1dec2a393b922520bec3204037806e01140fe8f7b0a8e3eaa0fec03522224cbc85580dd12d649d4449888f225244ec28b81f30c0e1a1206ec0352222224c44791291ce644ea022c035222200dc9c790d1008a4cbc85580dd1ef61dec7d5912909f214d488d806f09ba25cc93192c503eb223c89d40dd806e4e3c8689123007700d48888513008a4cbc8558893227e223c8948717227607cc92940378f42440c01b8f7b01ba41440fa912315d200ec01a91110a26017c01c92e51dfa446c85581f126c107d601b8f7b02ff440c1548163904243da06ec0371ef6440c01d93e280eb440c01dcecf05460aa486890f700aa45bcad08319072648ea01bc25500ee01249458301006e0bec0b5898f09f214d40178127020e446c054905100d64d4426e403780ee4a2c18087a126c611e4767917121a21dec894804922060954855918707ca07d41b9802f015200dc27c85470a6a448c88d806f007641449a38073853a43da01dc035222213744b9897512ee498c47592750fd204042e48686806f012412a80770f424d8c1b9802f08724a2c23c8ecf22e243443bd9129006a44448ba80a3020e058c01b911b277256643b98108806f136427e86671bce09746ca40359d9e00d402b80371ef605fc88d803b225e4cb42a08e5d225248c489d807321c61e848b8858f1f5601dc141936321a2448c88180a305f60044586837f0a0619046f34073806a00ec897932d225200dc7bd854102fe446c13880710f320bec855864100e643dc48f88170eda2cdc4d4821309c6440c4bd83b7124101ce01a803b225e0a24868938f13bd00ee01b8f7b007614ec0bf807300ea434415090f701ba404c87140dd80ea48d2039c07521a200dc7bd803b054243dc01a805700e60a3c0a590e3013a084c7414075806a01d41d3913a80eb00ec27c817f22361e3c01b8f7b0a7e44a403a90ab0e8625e44ec905480eb1e1c01b8f7b007613e40bf911b0f1e00d402b8ecf02d601d410389f701520374871809d04d609b41d181270c760e4c21f83db04863b04828830126a5037601a829901ba440a0bfc0371ef63b3c36a852b007644ba01bc03502fe44bc01b90d1271e440c767805703fa42ac9a0819683fb00d40bf912f265a44a401b90d1271e440c0fe80871d9e06a410f829721c6157403e821504a30aa487b4197852e438a01bc03500ae05fc89780372236196c14690e2806f00dc01a817f225e4cb489480870a160a7c14682a321ee438c8819347265e414441090ab15d207cc2cc862482ff05fc01a82e700760c5429b91290536438c0cb911b0f1e13e43c3825113ca4ec404091030c0a3ad4855431585ce0a6c871819700761ec404380350aa60a9c31393b121a10b9e01d803509860a9c86889e50629094612882ad21ed094601a80571d9e0abc1539103267e43420cbcecf29d605fe15390d0807700d401d910301ba4344153828f1ef63eac87140dd8f0e279201dc03500ae0abc15282991ef643448718f0d0f0e4e9c0cb826c806b00ec89780dd21ee05fc01a910304a20abc15282991ef64344871804d26323c343c393a704d609b403b82e7095650747604251806a440c0bf803b225e14fc78340598f1e0eb488d403582fe037487b803b225e41fc767825121c614247bd851f006a434402c8787264253ac99f8e6f04d6446c03e808120120b7c286905121562ad409481eb0f29147e12890e302fe14247bd803b054e44ba284c04d0a7e085c9644251807644bc91a805901ba43dc775878704d605fc01d912f05363dec29f92c7264e56c4942417f807644bc767817f1ef6094488d850921a253ac14d90e28a1300ec897817f09c30a9c7bd43ad8f221e2c8719137010a2822128c17f1ef600ec8978251062b0abc8814251807644bc3c7907f225205fc7bd851f01ba43dc76782a721a201649d5913b0c16380414d90ab21c6020499f417fa25209448688315223600ec897878f075a1dac152910302fe00ec897878f009a037487b8743215645dc547853b0296136e891850520a10c5612890d1007644bc06e90f7009a14ac18a84db054a440a26dc0790142052c051828f21c64f5c94b89ff03f62c8a1d6c04d01ba43dc01d912f09f2142428d911b22460c5603c81570141094689480dd21ee00ec89782510a12146c88d8f092245094606e90f704a2446c784852b0629094606e90f715d644cc3c38e6f20120944026826b059200ec897878f0eca1ecc4e989db0e6d0c5606e90f715d61e1c73793a7218e4a12128c5690af64a1429d912281bb00ec897853921a2) (ReplayFast.packedGroup 6 0x44cc3d989d324c600c445085692012014417481552ae64cfa02cc78105d63bac134801500260e641c6938725021d5416383cb04fd00fe02c911b001244bc15690f7006e00d488880390ed203fc57e900913a600fc931868922650166004912f055e440c15690f7006e0a9c868829b21c600d488887691d9e3a1417780ff201100fe004912f054e053c86840378012016489740118022446c01b90e3001244bc01a911100c2434415082a521ee440caad900900c644a410b9393135200fa031c03721c60024897806121a20a948818fab20fe0a8487b93d7226e004488d878f006a44444b1896525821d0c17090ab20a2083494e40618022446c01b90e300ee002489780350096018487b82ab0a0e440c894849b22ee3eac32086371e82199c71340618e7a012c01a91112ab627140ab9009007f41442e69122802300dc8718077001244bc01f90f70022017e150850700964342008c03f21ee44a402f803721c627fc31e929700ee095401a9111001244bc3b48ecf26be4b941d98479014602840e7959900220454855866520a2019c30089ef005e41fc3b9893280bf0024897804b0a3900fe01b90e313fe18f43d6929700ee095401a9111001244bc3b4955b05fe4d7c9729051076624cc01d9129007e41fc02f804b21a20a9488192612156019c4f7405f80ee0954964802f039e010e1b99496807f012417d802f02de199201dd55b25ca24cc18c830126be1eb417f905113fe01dc12a8009225e127c32b907f21560594033803b220619541b9802f00963d5a01dd55b201202ac01a9111007e12847678f61264e4344093824f07d100de004912f006a44443c8803721a2012c14c8295220643dc24d8aeb227644cc01d911b00f23c240519123042e010625c9128807700d4888803721a20024897829521ee2bac899803b201222844b292c100960a64881917721561e443a19129264e4e4c0ab84da807700dc8688009225e0a64881829521ee00d4888803b080a054488d8f59225100ee004912f2ca2054414a90f6806f0024147912e801300d4888800921c600dc7bd80410086434414490f700be41fc01d821300c24da405289a900f20544891911b20124b4c991803c80c30024871804321a20a2487b80371ef6017c83f803b0426010401a91110a8e14d4891911b25a625cc4b3926322661fa401e8569201205440f2403b808600ec868405f8012438c02190d100be0a2c881405f8082010c86880352222224c89484bd12d627d4304888f22760e0c39c404580d244da021c0371ef615343ed93e0808300dc7bd8035222213e402091290a1e13f4891911b008643442f29650808700d488880412252143c891800921c60a240b1404189f200dc7bd804121a2012c021911b00f21e7cb4680a2808700248718893220600dc7bd804121a24adc85583b700da4f84164804b09f200d488884fb0f32448c40a814d226e2cdc13a891d13b60a4487b8edd15d640249b691328083224c01dd10300120a2c8714037806a444401d91031eda010401b90f6808300247d440378012438c01d9103006e4e3c14690d0806f00248718041006a444402191330ede41fc9e389652582018c14690d11dba402401c81f912de2374048812920a204dc01b9122808700248718293103a43da020cf69007700240cb40378b564b4c88d40098082058c01b90d100123e4201bc03700123dec767803b21ee04d4097900920a2014403e908a807700dc0048f7b268e3b748288129201100de0208821007600247bd8035222200dc83f804321ee0184828805f008a25bc46e80910552145c7b44045808a43da030c041007600247bd8035222200dc83f80430b56446c280806501222354931804580123dec06e87c0808300247bd9123008a01048818251006e41fc01a911100123dec8918513008a010488182a321a200ec02193471dba4144804805f015615e404888d511c20312022d1231ef604ec574934721ed01060048f7b265e42ac03080352222144c01d803720fe010c04888d524c62bb40fa403b80123dec01b907f03ee07ac881932f2155002601a9111006e41fc0218ecf22e2434401d9009001241440558041224615e4096804521ee4f5c89b8073018e0b4c7c440738af21dd447289e10cba3e22022d0512012448c01a91110af20ce416694fd02ba238c14e8969220600f41d8850f2251010601a91110086206c899857d05a6208487b94fd0082239488d89e10b524dbc89b404185a600d4888857d00863564a7e84fd11ca44a448c888d008244ea004c03b201200d48888ecf22e243443ba807725161e849b1803720fe4d1c19590f7226e002489185ab1036446c899857d105e4dbc27e89e122524a0c44683cf227500261668035222204e4004911b277214d49b39599022a01148948217053a440a022c50f279d00ee01a91111d9e45c4868877500ee4a2c3d0936308f20ecc01b907f008e011401d934706560c8c0a288b713aa45d404e911b09f215240e09129215601bc03940458a8e4e9201dd051008e01dc3d09363006e448c01d804522364ee429a80a3081a4d72022d0ab00ce00d48888ecf22e243443ba87a126c60ecc03b803720fe136427d8073225215246a28045014501ce32089ee808b3b3c8b890d1006e41fc881821d008a3d9201dc047006a4444767917121a2)) (q (ReplayFast.packedGroup 6 0x3e2a06ec25504a63dfc15482ad1d264524063c8930f7e2e647cc40c581ce00e417b80ab28b2031406380db80721a6c584806d0659031e01c869b068e2ac2062c69f286102ae01c869b146e0d1c514409d80720bdc00c80272d4652fc07740858c7e470203ec6dd00ef110c5a7407588de48b2039c03904a60b3a037c455255e067c1d7406d916a2c7a034c0f91fc5019640e946280b32174aaa405588264b2a01cc01900d20164b2c80550ea61fb426985db00720d84a5f8065156101a601c806900b21d4c12a801904a616540a8916509aa1efc32c406980b21d4c00c916509ad016602a805900725054a3183611562518c032c8b515a1016601c85e500720d7c01c805902a2019202cc03900ca052c02c881d06b2204c12a82531dc63b5c5928ee700da15e40348b1280db095412990c121b20a3c886406984aa094c596830d2176437c86c825f0f1603fa032c25504a6207432c406381b61bbc38481130fc9016637692b480ab00e402c806302a20154a314063a4b60162030c28b2361017e8f2919b051e459a02cc03906b22a7401c825504a643948698e97051e44e440b913080ab0954129881d159a4b3c8a6829b2309010650592230dfa010411e40518cde4a9a025c1a92a9d0106a238e488073012c0208255003200841298039013a3e12025c0e7004e3ae4510404184ae0964020844f09220dba020d30901ce28dc12a80190042094c5288041013a22d43b0404588fa5732020c03d04aa094ca5194b904261a9a01cc0e7146e039c12a80190042094c7c280a1007a52d451883fb0f7e43fa01ac25504a609bc7498a44801f003c022868d006a00e400740378c6600da01cc35900823d3a01ac035001e0d64346880910ea012c02080391045012e007881f22c900d60078359008200d2022c81d22c90106a5f803d81ce288201ac85d007e00d43ae87eb101500d6346803510fa3d3a01dce5f00aa18da01ac68d001e046c09080350b5e00fc382803b263a21d42f4868d0bf23b9418f831706ae215c01e86310d923c741c78416807b18842668a8480771a3432f8f4e806b048408d868d049617e43828661285221f4772885724f1003e404803f0e0a00ec01a8115001d00d62fc868d066200f49af8035285100f6198868d10fa11e498e83332522168c217843d007900fe2fc868d0e0a13c4426400f8242046c01d800f10ae3b9201ec2c32b3e0ca431987bb1135003e346800f10fa00ec7a7400f8e0a0484346824b001e16aca1492791dc9003e40487bd0e0a00f401f800f0242092c2fc868d0e0a4a14022931d0082198a022d31324f218dc4319268808313c401d868d10ea197c020863700aa04740c595a1285e209a020c86110c60afc9f5403f8e0a157c2e7839f0b6d003e40487bd04961c1401e80a50d1a003c989931d21e222247c2400f80760474114800e807b17e4346935f109a3b6a007c11b00761a3401e800f1dc900f62fc8705007d00ee12588090bf21a34382802b0042006412a955914860cc42158437022a173c01d87bd007a077401fd31d0cc616bc3749342807b1d4c00c80210142134c73e95131daa288201dc5cf0ea6006412b82530bf21a3438285dd0b5616940a684d30dae1baca8984af05ea12fc51d40398bf24e5ca7385bc806f1bac3cb9226806b4d7c1ef4031889e1cd2008c82b0f8a20b2004c3db07ae10fa000c03522220024897800109f213fc28885190a2a446c8918f7b2252004487b803b1e1203a2008c009225e00d488880010a323dec27f911b00f2145489484f900bd00060009133006200447bd4031806e438c004912f1d9e0ab415782a721ee440c02c90d080230004899803721c60044004912f006a444403b803121a20a8415290f722061ffc2998545042e446c89189bb201200f42e6896520a24b0418d937f107e01bc8554031800244cc01b90e300ee00440189137001244bc7678aeb029e1e0402593df21ee4024136832505e20b8c15587ad2206446ca2083cb09623b041939050806f0024897829b051e0a547bd90d115d643da018c009225e00c487b803721c60a6c1478f7b15d6434201bc03121ee00248978ecf007201649eb84e121a100c6004912f1d9e0ab414a82a105563dec87190d12206012c1788284800300248978035222200c487b82ad052a0a841558f7b21c643448818001201235644179051065644da000c49b227601dc0088009225e00d48888ecf05de0a1489b878b0002446c29785330082448a000c009225e1e2c008803522220004891854502a644a40f4820d0c0e32848554001801244bc3c5803500024442018c011006a4444004912f0ed200c4871829b051e0a647bd90d122061ffc025849b042e14cc2a289b92276446c89190510aee14142e689732012498c1749303079e0e7483f4031802200d48888009225e1da401c8031006e43441538f7b0ffe01dc10b89bb0a8a402407f91228063004401c80352222002489787691d9e00c450491370f164cfc0289009211a228201cc009225e440c7418f0680630024897803522223b3c00e801300fa01dc04290511ef6446c1579103264200c417482df20122ad402288a080634c84133826b071a1d2c3a6928105020b1c1e54011806a4444004912f0ed23b3c0088f7b00720ab4157829b054e43dc88190e321a200dc01f912300b2) (q (ReplayFast.packedGroup 6 0x3f1429e8fc6864f14fc2a09204863f4c2425186ad063e481c7e2804d28910c7e18f8fd51fa64edc0099448863f01e4b3f8668862b4c2425084a3062a1ab48fd91e91f7a01e49db431589421cfc39d84a309f21ecc18a91e91f7a14d48fb43158942128c18a91d1112647aa18ac5330a623efa118c407046109be36d86f90942129418a826f063e15fa137c5c904de0c96302863d05f74c2425084a31d8a3afc17d8eba84df1b6c13784a1094e0bd44c989bd0c1e210c71b94b905d10c5618a85c90f9a1b6c37c826f0942129c2518325137a26fc4e4899f05ea26544b0864908461074308860f03da210c18b8f1b05d10c9636d8e3728c60ba218ac6db0df212842528315064702f42c0831f930a4e4218ac31f062a496c559431f8db61be425084a70946129445a84650e361a0c4de89bf083a267c4ca8aa90c9207b4308431b8c220c660bb8a58862f22d424443158db61be418a871b0db61be425084a7094626f44df899f132a58ac32486110c1e21c40d4817702f6210c0108aab08062a9218ac26f24b62a4a17fd4570b010bee29386ac85ef0d849364255932a095217ac4a7094a1be44c042a1894e128c15042f18df20a9a177c5810e021842176c22305d3288c55989c715250a9e25384a3054d0b9e2e78229045612842518f291e2e13cc171c4cb00550b8641482df90a2027a169c285059f190c72442a184264ed20fec6e50e061a7435494b924b6528ca7084510f92068c15093d10b4a07f2166d4d922250afe4d88610855f496c0758a1284b31bec12c929f2d090ab60c18136855706cc75142a986da2e52153c21313421922150c7030dca1cba14fc5650a96154c026808e853b02f492b426f8dfa11c46b1867304dd0a5e53a8b6928b22aca148c4a7094621c432742858446129c25286c1122e08f213ac4e526724fd2137c91111960962136cabf2a3e2b12135c4e51595097e2728b7684b3129c25181b10c91095e3839428840b02241ff820484ab1854358861884a71f5454042518e4223dca6e424f88ca0ad42228eac8487488c5058ec884630db47eb421785760d4cabf4019807e1bac1128018842b00fc38286eb044a1a342fc8661003313cc8a285630aca0062109c4a5094e2542108c7bf0bce1552106c0d320ae02ea103c18301a507f611283cd0dad07e622689b683eb0d1495441f18dba0e820f2c45b2c9107663f7882882e305c46f441a788ae08da0cfc433066d065e3548f9680e301c490492d2831741cc0bfcce9188a05ec685416f8efa00de3e3802e8033006401b4031803200c20b2c0191e9d058e00c8b5e81670064059416180322bca04ac0190129055e00c8aee82ab00640d3415380321e8a069c01901a5033600c80cc82a3006415f414f803221620a6c0191079051600c8aa68277006454d4139803223f209bc019152904d600c8a5c825b006452741298032292208ec019147d046e00c8a26822f00642de40ff80322892074c0191435039e00c8a1881b7006477740cb8032279a063c019022d031600c89e2815700643f0409f803222f204ec01910cd023e00c81d880e7006442b406f803220c2036c0190fd5015600c87de807b00643cb40398032032a01ac0190c6500be00c85e88057006401740278f7e1352010c231046610ac36182488033009c01c82f70d36095400c802104b2094c03680a300aa00ac10b820f0422221c1f38b35185900ae036803905ee1a6c01e809f16e600ac01080270032028c01a8b990ea613545b38b0904b2015459c825d16b6039c51b825504a6454c8a3916b052212cc8ae808f16c100d63a9801910ba5a8c352955e8057039c01c82f70d3600f451b8027003200ac037809b006a0674a5f81a280df00e417b869b007a2c2401382550032008412c825301464da417d805516720974037833b164e4bc459a90be807b00e401e82f7013e01cc037c039092d00f601c82f7013e01cc013875304aa006412c825300de084c10b8055294600f404d808f09a643c485e90ef20e243a4447860921ea18dc3ad408f8dda1fb42f6882d111e228a037c06f004d01ce1a380da80df008400c80a300db1efc01c825504a643c201ac01900560964129902700dd009e01c82f70d36039c12a825300da009c51b8a1d015610048aa8035013e1efc4498a5114761a04062402780da00e417b869b013e02740398b7314e6023c013833b164e031c8138ab0818f105c23c8e4b1561023e01c869b04b24b2c01a83ff167101ce01c82f700da027c04e825504a60d1c8aa87bf00e6009c5458b85011e3daa039c03904b24b2c01a840107f629aa013c25304aa00e48aa950705ee01b404f809d0032009c44788932972031438b85ad0bda206c0778072818b00e412a8253299d027601c869b04aa094c5848b1f01b629848aa84010f7e00d45878893011e1a047d3406d80720bdc34d825504a60314a83809f013a01b4584409d84aa00e412980c52a0e0bdc34d80e7013a28dc45a8a50813b094c12a8039018a4554063809d01d2206c03940e98072031c04e816081bb1bb4ada40c784a6095401c80c522aa52e44478496813b00641298255007203148aa87bf0ea6027426a82f7004e03bc37687ed0bda5182062c03905ee027c06d8347018a00e417b869b04aa09641298b7300aa2ce412e80dd05220a4c14a8e93018e) (ReplayFast.packedGroup 6 0xb9c5ba42f1809e0fb4174c06f0d3221e4a5942e796b211cc98482f714a60ffc17d422f90d60852027d25b294608b4027822f0942518ca5c87e71742217426b90fb2816442a171c5931e350afea528a4685531c1c3f8847724b6528c0b0824885431bc408982470fca5384064808e8457102c24941eb83d64c2456984a7094a08ac55f86dd04162acc1508a2305da0ba437a86c1122e27b41b08a5b2bd64c6c55542a1a6122b4c0f5822b157e172436e84a1094e113c37a95e9158a0aa43078843114e0a8445242a9a6125aac56942a183d64c245698163159657a437a822b157e172409386dd0942129c25287cd0fde15fc54c80ed130603044c08e611cd61a542c8422b84165a9c559420ba61222d456941eb82c62b2c9848ad30942128c0f586dd0db62afc562820b05ce1a2c3478ab914b6172cb17872112fa2702105ca2326122b4c0f586db158a1b7455f816315961284059c5cf016608ac1148ebd021e0b8a0f5c20b03d62aca105d30915a61bd41b78a9302c62b2c25384a516561a0c15383ed0416296c18a83f7154a0aa4555420b8e0e07249198e9b07722aaa0f5d30915a61bd425384a503d611dc1508a9283d7058c56584a303d6088c7968f3f1526194c32b824883d74c2456986f5094e129434141638416058c0f58ab3057e230454942bf841607ac55982bf02c6088c17881bb2c222aaa0f5c2bf2612082c56986f303d60dbe45a832483d70afc984820b15a607ac4af899b1c6d07ae1058a93057e4c245698163116a11940f5839d10d62aac0e3840d08f64dcc552844307f60c5a191d5e915650afe105930915a60a4636d82911589082e0b1930917420afc1918a530416516419b420ba6122e4c250836f294606340c8818329b20bd41118f1515fe082c096436f8de21284252898313260e841cf836e87434c2425084a702ee06443088b9e8647058c5d0832329461bcc25084a7094605dc0c6819103060cdc5c486111326267c32481a9094e12940968af104462602191c16317420afc1d086f3094212942e486dd0646496a1d0ca410dba116c37883a114724f2481b923924ae213c0bb8a2b146602f4a318409145a1f34a4d8a34874322d425084a7294605dc0c88a470c2226544df87f6873f4c2405e80c10472115c590439d8df2129c25188712aa6390a1ccc415071b1aac3ac42bf82c6516415f41cb9302260c2c341c18382072c06942bf82c62e8415f925b294653840648183066e0e341cc8af7020a0cb409a8dc716a62da443888b503d50e66a51925b02ee02f425084a7094a18444cc898907260dbc5784393a946496c064838fa9c20ab21c6d4a3030605dca7093090942129c2518b9f15fe1844196899316b2267c37c88710c8d0cde984837f173e1b7c5c942bf97420afc19b837f8db61b745c4433797420cdc4c189930942129c252925b294602f40bb861117120dbe4b68586866f1bec11184a7094a260215fc6fb04464c2425084a7094a2e7c5c994a30dbe05dc15f410582160412196d4d703ae0416082802a81cf11dc07340c788fa031c122432b91822bda194c4a1094e129436d82be864f1b6c3088995137e1c7212cd4a324b6538406882ac82c74c240b18a8d14b6096436d94bf1505096622d9309151a128c253825910d658ac4d08995094252e4421860f28ca2a0a12cd309151a1bcc25084a70946129412c962b1342232c50886ff12a229d478f96a72bd2536212cc25926122a34379845b0de2128425384a528c652e4a3288431506183c4c982371302164c791425988b64c2454684a128c622d443888ad14ea29bcb5395e908e656ec17b8a7d29b2204c40f8a1f0b9247ca106c1d708f61bac122922903a21b34069820d04b1075e08581d6864b129c25282a184461a0a0f5c6f3094e128cb1582a11196108ca53416382c606c40f58a9303662aac23d932a854f129c252871d054e26f420e898083d7058c0f581b1036606a4a5f8af716a611ec4da431588860ff4153c4a7094a2aa4211868284df47642c0416382c61bcc0f584a7094619244d3890b04de0c54153831f24420fb4aa5431fabd22bda153c31f03d6058c18a84a129460a9ca5c8b690c5218bc88542a78946129c3798649134e242ca51817704025384a3194b908b612842418ba125b63aec87482a7103e1c54884431f83d6058c18a826f063e128c25386f30c92232c4e0871d0dba0c94a5f8b6903f22e22192caf12d4e2b9a18fc1630de6128c253864903d60c544d38961063e119453b902716890c7e0b181eb297e0c5625184a70de6192446589c1158a57a45598e3705231b74b518abe84df128c25386f30c92269c48b957082c707ac9848ad302c62e7a12cc03d269d058e984816315fe0964af48b7482c74c242298b4b04de2d6422d847b02c509be37c846b10e206cc14883f306ce49720f5d30904de2b4c0f5860508b6536492d8593093907ae0f5863d0c0a4c2425084a32216441c7b785330d5907ae0f586df06290bee1b28b4a83d7181431e82fb0df2128425382f5054e264c0f5431584de4c245c98ba115a509be1378325062907ae0f58610862b1b6c37c86050c7a1d1c25084a70e7e1cec3a284a3094a0bd415082a713261844307817b03da07ac34188ad109227cc4f889dd13a61f4c18a831f09f21ecc19385270a5614a47e84327864e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3541118a930bba038401e866d1446026c014811314aa2e5c0af82872d961962003c1cb0f7e09ac13684f901c207a4005800704ea02447be42758e7e1cec46d89d90f6644c20e5c0d5048e2b2c135826d03d62afc37981cb174909b6250852b222509ae06a803d048e2b2c3378ac50de61efc2ee80e10cda128ca93854b013613045118abf0b923c9c0e5871e848f03542ee80e1007a19b425184e5161a2aac37a846b02c6283c79682128423457c7c7835f1cbd07ae06a803d0cda19bc56284c10421072e17a89bc81c3035452d80e101aa288c0e586f5007a19f45628677159617e43408ab90cda129c252870509ca177c987942910d621f40d48aab08d6058c5078a11128a0f0c552886304da1b744a8842705da0fdc74e40e181aa296c0e586f5007a19f45628677159617e43408ab90cda0384549870729ca2aac235826b261e50a443581a9115e284450a894513360f0c0f88aa510c609b20e5c0d5007a19f456280e5916a0c8a070c0d5007a19dc565867d158a1a0455c84710dea19b438284e5298250a438981a90509035601e84a3297e035407080e50d0219f45be81cb066e1c4415f41cb81ca1a0433e8b7d01c21bd433681cb052e0aa457b8471050a06a40d78f0b16a5072e0e58b7c81cb038422d86f1150619ec53c80e514be0aa414b81cb916a091a072ca830cf629e436d80e10dea19b41118471050a084c0d4890f25761c1427280f30cc641340aa866681c3038433e82d281c32a0c33b8b9a81ab00f4a5f80d50dea039407082a703d50386070866f0dea230492d81cb017a22d4178829c81c31bd45cd80e10e2e1c442e48275171209640f540e18dea038445a81cb06560a9e11182fe81c32e6c37a80e106fe2e2413a82f103d602f44d140e1973619d45be84a32946496c0c180e10baa13a488a40e5807a52fc37a80e5054e128475d82fe859b532c74a40e5a97e139417140d5a97e00f406a80e50599091e25084a3174201bca6c84eb23d903961238297116a1bd4a52837f29b20c7c0728a7c863f128425186810cfa19dc5be8b9b09ca441a166ca470cfa287a14bcb690cfa29d2123d42724b602f4a51817708b61bc4a4790270f9a0d54a0382470cfa2d145a98b1729362cc2123ca6914da29bca4d8a6281ab52fc01e866d059a528c92d8297048e072c1038415012603541714297859a0a5c1938a38852f1bc491c925b294607a4a5f803d0cda12842519427294a081ca6c8093039a087c20a93e9052e2cec585867b04ba2d742769168859b52fc01e831f059a0c94523867b09ca28f2192d25b294613cc10342cd916a128412394a505990c7ea5f82e2862b2e843df85dd29b2152a17fd25b28c6164c3e694b9108602f4a5181770942129c25291130e261c5c4c0939b2212264ca4f8b890942129c36d861685c7518c25084a324b6164c88342a788b60a9c71e82e314b1038606880e100550bee069925a807f13ccb1a403788b64a8c37582250bf2085401f914529ce21d401b4019842a0064988963485e3128425286dd0b9216048ec871e85a719bc54442bf89ca175488a4275894e1294111895308e20b4a123ca4d0cde291a0f5cafb0cde2bda0e5cb6d0cde2da20bac0b10436412c023802a809f013ca6a818d030604120b1c8af116221ac3fc827482171c1c2fc86eb044a091c3f29379011d040eaef854b098603fa027c1c929a6535401084330856042c246817501a500f602781eb02c600f40e58afb053a1bd436e810306de2db20e5c163057e00f4544804f03d6072c14ecba11719072e2b4845b0de21bd425094bf204e2e6ca6c8b4902f60ca47918f15116a502c9108b6c807b0afc02781eb007a0aa40e58a5f063e1bd425084a70db6409ca5c8adf108605ec3078329133a1074213893f07fe0e220e5d6a70206088c37a8a7d2bd2409c5c48b4102f60ca2081c2230de21bd425084a7094a1b744c0898328c61f3414e858681cb496c05e94a30942129c25294b928c6040c3e68f23039500f615f804f0dea07ac22d831502ee0e7445a803d05f61e6c11285cf148e039417842a780ae48c4a248f1a807b119445a81770dea1284252803d054e1b7438c89bf130a0bfa153ca7d05f61c845c489c90336258453b8b40807b119445a81770de21bd411282a714fa0bec5c485f903362d041fe8b5512ae256c50589070dfe080443581a90e0a4514335856509e600f2153c8b50dea1b742e48325054e287c1738a5e854f1bd445a8401054d0e7618a8177009e1bd40f584a1094e12941ce8b630dba52e4a3188430f9a52fc5b4860f06522664111898915ce15fc38385c9054228e21cecba103d50c56a5181ea857f07aca51816303d60afc02783150dea12840bb8191031a0e745b4845b29720ca434c8ba125b63c521cec1eb02c60afc18a81eb064f1054174431596da1bc422d94a324b652d4a479307081246840bb80bd16921f3419c8b5728ea2c72178cb17088a0c9a15fc04f116a1bd40f5816305e2528c45a86f502ee063c0c882fb168a110c18a8337091e2c5c15f832788ca22d437a834b0916255c4af8a0b133622c439087f90b86172ca548b7c862b0c941538af707de536c5a942fb8942129c19342f18942129ca51945902ee0c9c5cd404f83d6058c02742e78e0e0a82027d3091746013c1788a8d2612409c5a583fd07e6) (ReplayFast.packedGroup 6 0x5ec38d89bf130a2654a8c407d81a20ebc03e83cb079e053c37a83a101a20d3414b43a199a211146708dd5197d053e1e783cb00fa0ebc37a814e852f1fb437687f322ca228c428809f184e00bc3da88230b860eb41d0414f88ca1fb437680d10bae0f1c3848f3128c20a5c02992f723e21fe440288011162053c50b83a71d510f3e5d0807c87971e3403ec3af01a20f3c1e5807d06fe344c2e483a1069633421d0c3dd19a101f606883df074201f41d1d4bf079901f61a6880908ca1bd403e85c30b92172c6cc8d5f1c4650944ab9223047e03cc13a407d87ba409c03e43a18dea0a5c1d086dd0b920e8a1d0c3a11abd0e8e1d183dd1a550f7e378845b044a528c11a8709031a0ab492d81e520ba02d41edc17329710f5e892881f21f10f3e06883cb07860f2c157d4bf055d0f3636d86dd1c5501f66cc807d1af90f2e1d791a106fe1fbc3ed9603233e0e9c42880ff02a21ed441288230672170c5a743c381da0ee619b900a875f0ebc1dc8d048777214407f43b99742034470b85c92342363c06081f1137e26141dbd4bf00de518c70d87cd0b0612cc70886ab0767139c18a43af9a0a2e840688e170b92326c1d78d8f03e20ec64e188f31d190ebe8d08d0481bf037c01543ad8db6345a1d3c44319dd0e961308263063d05aea51818d02d6496a1bbc37701d629621d1d6410b3a03e42228d6e874336647368dca873f05ec100439d880e461a1bfc6dd1a250dd63d5887e852f0a5c6b783451b1d0dc622b960a86df1134194c41509250c7e18f832886ab092c6a843379a260304668432b817a3bb2003c007118d0ca600389b2864b001c99e4323800e1d2218fc00711850c6600388b8848f112c12342ff81820bd615a833f05b5050e045814285e31edc13e87ae85db1594a7742e38dba0b4e1a583dc857f0d9ca1142a787ee3b1a14ec5c90e350a5e1a59632850b06bc55d425781f211b404483431c5107f61a183491add06b6a45827f0102371a0b5c0cf0559059e37890368017210c3e68389001652ba068d30917a2034461b88b5184657a4b5386f12342059c5f088c1279207946e3816b1425059e61b80d1116a308c0d68c3701a201bc3da9027181e4684a3188b51846113c180880502ce2eec9838415280e516c40f8c1925aa0fc487f4167986e03448d08bf3204e303ca3187dd2972216c45a8c232bd230cc37a867d02f60f6460c840b013a4fac1ff825d22c503460b38be101a21bd461b8bd103fa2812068c0d1261230da05bc70308ee113c05b8b3f291907e623b870903f2079491440d197a2468412b40c7a946060c92d94e1018e034409a425797e62f441428c2302ce2f84384829d052e0cf412b429d8db61b7461986b318610a5e5e88285184611945f984450916255c50588b10ff2059c5f087090de2116c5a785c31742496c0f2862d1c990a16378816717c211dc81b93c929720dc41d38bf32bde303a071c7ef0e12089c92286ed0b2a157c2eb965b10721e0c94680e301fe054426a84e7271109ae1a38b4e84af092c60141ad909e300a0b3c26b050a095c6018bf3056a0a5c611844508e2088ca12895712960a1c911957102ce4aec07e80fb0dfa282c45888af0f2620d45e880071496518c5d088730f9a30c44fd81ad1dd90a5e12b8c0317e60ad4142847104462f44a3187cd204e303c223829718320d9c12e947a852f2f4481394b908e6303c5f9840b28d22eec9f5829187fe09748b3428788e2088c9118a0b0776252a142c257180609ac19d8bf284af095c1358bf3109e0d1c611426ba3422f4201dc26727d600ea12bc25717a209ac611951d0dfa11c460784430916255c50588b10ff2488c95d80f312b2249c1428c3728c61fb46188bf30f9a116c60794bf18665364143881f2bda097416c90c50af245ca143c5ef237e12cc61542858886518c3f68c310dba2d3c2e185c5185609d6a63806e84d72f4412b844d181e09d41358bf284eb11d41a7926c84db11d4936426babda57ba12bd02717a1091e1ae95ba845b11643c684cf2c8a1e0c452421391322274414885104171ed403641eb8cda22720e5c3751e25058634c885511b2217c209806d10f2226208dc1650fce1f74085c87910ea00ba072c0bd0f9a2e72070c709022617649a540d5844e157c3f985d70b2a1bb43f690590dae165c21585ff0c02014c07f811a818b02f42ca40b3885e4cd2048c7f5115500a6272855f0baa4f9a005c0bd0631001e984800715a6496c0058177017a00a49848007173e2b4c25084a7094a52e4a3188430f9a1fb45c983370b0e1c0430b408f845a06640858161018a01fc12b403d8e0e023c1264029a612001ca5f8ad280174c2400394a315a5001e00380d50521001e01e80070e1e038406a866d094e12940058ac50cf619bc55c8acb09ca082c5868ab31556394c549822308d22544142890f0352177495d80f325e9002e06a80e4800f0354070803d0cda12840038ab90cea19ec5658ac50e0a17e437a800b1446589c5498e51016626f455f85c50e3d002e06a803d000e2ae433a8acb0cf62b140078a9f08de1bd42fc80e10b96002c109841d04462a4c72981f51565002e23786f501c2035401e866d141e243c4578b3d10d64c34549400781aa12842ee87bf048e2b2c13584e909ce001c00580290a563aea014c0d503d62afc2e48f368017)) (q (ReplayFast.packedGroup 6 0x3de0048c671b02362c36e8cc900de52fc81394b910f236346ba88430cfa05ec1f9854704023b4c0d48e8b1b11022e00496290b1a002404586f50982050410a86dd018207c44de89c3141623cc24881431b7237dc67f82b5204e518c07b8dda842b37e468094bf204e52e4b348e15092e377442189bf02f60d9c22383f32ba9050664b8c8d18e6310c36e80c1056a409ca318c8101ef1f342c5408b8e0a18f45838c671b02362c6b586dd08ce1bd40f889ad139626f44df89c310d61e4c43787f90ff6282c4c2897f092236240458681028203cc07b8cc9042a363425984a30a4a136427185c112e6155c19287650afd163645a8465001258a42c686dd0dea07c41ee8b4f00ee26f44df89c90882282c4c2899512c2519424884190b1e331c1fb8c3a8b1f409ca3194b91aee35ec63287cd10862de22c6c6f50b1a0f74a1286db12ae257c505899b0dfe1244390886b0cda059471086811949163637a8c691b0648744ab895f1416266c24887210d02364a2c5c367088e55222b3cd6b018236ea162c567058912ee02384ba8b0f49bc93d88050b75045e428885b022d152693785492c69129627284a48af30c148d4441b883610d41ae844b2b9115dea45803c8abb2c0c9ba43d3834242021e8d2e507a60f44333404d809a135a01ece3529f200f22a4d26f25c1151e4828907132a2704a27871a895f57a4b30413390f21eba097c28128761e84412412ba62a439409593d905263df2095d053026604ac097912520163df439480a52776151425745438e0a4f4c9728ee88a57037c29545418ebe3f6a29fc6c5114d025604a8073044114f6374914484af1abc36e86db2cae123c12b8ca4807b38d497c803c83ab139491e404383aa010a29cc17b1879094e1299153231a0a3c8e3453780c2227a26ad3bb26261352030c54b00c2154a146d0c50a6e3ec414691948a6f0a8c7ca4535a1fe14d414c937a8a6b432414590de80c30134b44405f80be018414c82a5229914ce8628533054a0a2c8d34533a3ba0a3c8ca406180c24612298c1a11efa4204046817e8a5b224405342eda4de522ca1d827f293a4c2a0e9c6f7121a2cf2067cc790cf631d203dd2e700f6074a05dc02b019e02ea15ec2bd05d914ae34b8a7a8013464436487db0a2200221f4c17b0cfa0fa438d45298d022aea293c67d02f61c6c1c2851f927e2722078c85f01e10eae2a5804d0aa503c61d5957501e1147622f846117f114661a2920a8a2f1b7467b451586724a9a289c6db1a05077637a8fac808b0aec02240098e0a085c8c884592c06467c362885101fe054443c87b509e221343d794010cd61a6404092892c0e00240ee40bf8d3202fca3e41038d2a040a288d23f0e0a4644b01919f0d8a21440a880ff10f21ed427887af0cd602040ed827e8a1b068402e90808a17172420241038bae1c1427287bf020600a2284c33900ed141e9118a0b0a0b4aec3ec94848a07355c33e8c588a031ba42b18565006a01cc31a44ff8452554227ec04d00ae086a048c45910b6024202ec05d179d08e622b802b019e063411c44fb8dee58fa276d39d0cd5054e378887902a513862328bf716aa2eb226ec465137a272471d8961062d136e362918289ab135c2a844d388ca2d52266cfcd1df23eec8f344cb88ca13062379698897f13c443c8666897b172c70644bb8092296225cc5ff108112c64358b2a895f4134b1a44ad942a1242255c5c92c8107d622181f4834f110c25640df839a069a067c0cf01bd129e1b995cc894b1c14b1a93110cc1006634685f90031128e259962e894313cca3e40378d1a00da24fc3f71551126e1fe867d1551125e37a81f10e3a385433e8c9689231a54058448f8db61b746ae4483910a52e2229c6971e850bae207884b10be236498382eb2cf510f613983be886f09ccac041d389e6199a0e1c5c52549069e0e1802a816317740b1407f8d320dc4a6a81c928fa074c986807f0d8a00ac05881a6855b534c21994d50392046409b82ad292d108e8cf807d06ba1fbc22787db093210d4abf44058dee234459e42f38de201f420292572472523c179844f0812538498384151cfe39dc23a96a700de207c409881d03ca55cc13f94c7083b02848af44058de201f4b539037055d007ea5c806f111e201c4154013803e004c0d14403809239020b6c02502da4eba1f4d29504090f7e384935901b50f3e07f8822879740e4817860d1fd901f6984807c878f488c22183fd1d550ede1fb83fd1bad053e076903a80fb053c03e8ba11a35053e03e814f1a35085e22c87ef042e467a0a7c07d1c3e03441b28df5029e359c8d08d9f06960edc03e8e2f01a2367c0608e1f0696518c3e682d8876f118c22183af924e25641fd8484874f4094765414f8496119471780d106ca37d46e791a11b3e0f7c0608cad07fa38fc4ac892712da52ba03ec07d029e2e841d343ad9c8e208a1d3c8b51a0904762af88390239053e03e88b500fa053c68243a18f6a3a3a0a7c8b5029d0bf60bb82fc852f1b7433d84b30e3647642c1414f8de246440688e171b1e172406082971aa23a1c6df86f70dba52e442194630f9a2024a5f806f204e386c6f0814f076e260c4c29223137e4aec38d80f30cf6544470842979c2e034437891911b1e03042e494b91086518c3e686f5297e409c6f083df029f386c36e8c9b2cbe) (q (ReplayFast.packedGroup 6 0x1c2270c46b09c1085e3ed82168847002421141cb90ee072a1dac44507690d4636d83508a07118c72244ed8cee5ab2270c1b30bc512de37d91d485cf55bc675403783fe22d40ff82e7006600dc23286dd0b9217142e181ed09c2140c71b89c912c212dc53b84ed1b4912de08d8009096d140e08d86f50cda19f42818de51a160ff4221806f1c8a14460d484be89db4a6471b87f91392258453b84a30a4a35da270c1ed08ca31d462c8c830886153c3368c4500de201443c84f12ca50b9e01b803303fe1b742e485c50b86046c28881ed09c2119437a82e717da4cec605844507fa2aa2173c11305ce38d40bf81a11a1619f494c8cdb20861fe4186872b0b0e424a270cbb505ce311226bc69509ca1efc2a581410756135c3bf80612a4e228c41689b903a9131650a8162896f0abc28644b58d2a13943df95270282022c2a583ab137201343bf95c283bb11c40ee40f788da088c98d81af06ce0fcc48789111e7622fc4a280f6853f1c1427641ff82de34040b780330b8a00dc67f41ed90aa2364ac187e700da1b1c07f8f9a806f00cc2e184e502361a543df8537006e018444a887d082d077627287052446282c11f823d01e606a480b939d0ff24dc4335408b8e0e139434a87bf0b720a7cab0403790be215446c889510f201b2019c033116a00dc0458dbb18e634c437b86dd08e2046c6de867d15761c6c0d481af137e36bc4c2899519b252e4a31806f10861f345bc8db90d2a13ac9aa4037806622d401b41418bf21c1427285dd0f7e4c3caef854b098a042c07f921a806f00dc0ee86f70282046cb348e150cfa074c38d8c1f137a488c95d80f30bca3404a5c806f100a045a0a0c16f006e07740a0867d0236340a0a0c6f70dba11b455d81d30e3606bc4de9223257603cc0f68cf302822f242f2811b19ce0684681817b20f1050643e8455080e0504057c0af112d07b642d885101fe045c2f28bc883bb022c01b8d4d0dba1bd408d8d4f0cfa1c6c4df89c1132a241c0fd84b51a7632dc6a5817b29b201bc34a87bf09d621e43338551035207fa01bc16f188500ce0f68033096e077427080372cad13862c684630dee1c7c4df89c9130a26544b08a77204e369c18987f902364684a5c94631b5235a442187cd284a0d2c5bc833909c21c946d2458d8dee31dc36e871f139225848138c710b13110c2a3c3fb29e107760f684b708c61bdc01985210e3e26f44e4922312c230f40ee931b14ee21ac66a8cd710be101c89288d91036225a290c6dd19b912de0f68033011634d462886dd08ca1bd438f89c912c229dc6978419a04e32c20f6c033011634c423886f51b761b7438f89bd244608f40d489ad10d6272c3fc84fb01e615fc66c40338066046c0b7965c806712dc23080330116151c37b96410e3e03cc4de89c92446258411e81a90626077412187f910d610640f6811b0a420f4c2bfc2f900dd151e23086f50e3e27244b084a314ee151c68f91a11965151e3ed9027195d12de04584b70dba59a46a680191a0112de25b86f50e3e26f49119571035211bc4e584fb061a03cc1218405135a21ac3fc811b0a420be49c6806f02d21432290c3d711b112de237808b0dea1c7c4de8a0b137e26540198d4d0922352c34084b58236353c25981fb1a7632dc0bd94b9108618620fdd027196d05a62f292e5235103f625b84b5063d00ce045803301fa1b7436d8c47006e329207ec0fd0dee1c7c4e48961094610140b48fb3175505a67d9800881fb1bd4189871f0ff227244b084a3189e151c004403381161bd464b8a7118ae1c1436e846f139626b4111871f09f610143fc87fb0ffa26f44df89c301e603f407d8bb30bca0a84911898512fe07ec2dd8e95192a08f472884d90aae19b44a8816910661a3464c84b30afe1604291852100661d9418f4563992e4aac6fc42a18bbe405a045c563116a16342b182a108ca1bd4a6d800901162fe45f28bff175a0fdc22288f885431c1c08982a11c6a119437a8c3d19ba335c36e83f70a22330c38f84450b1116362b188b529b61634004856308c2022c37a811b2cc21c7c4de89bf1392282c4c2899512c212442518be917de069c2c78bc08b231b7436d8ca48b1b158c3838113054238d428885e502360504b2e858d088a110c662458d86262d3c3fc8305060e16ec93790608ac7158c6dd8c730dba1bd408d85111b7a35ac33e871b19b2270c17388f31d1a2fea2c5c17b088e24f22b1c16f0ac6536c0458bc88ac714443838113054238d42f2811b028259a40d08c43199233cc6738d03056a1bd4237844706ce05ec33e8e911e661c6a2a3c5e50a4b1fbc1af882889c70d0475044a388c2128a260c445067a2d3a251c33d2849125e16d924f0e35046e346811b22c90c962f88fa2861311145b7416f8e0a00dc37894a329c2518ca5c958303464bac3be88510c0213fc2b1816f0216585a01cc03915c5050646c88552b061f9c07f939681ef0c241df408b801258a42c6800901ee1bd4260814101161b74060832501da3fe47ff85dd103e459446c969b03421c6c7f289c302fe23cc0a143258dba1c1403794bf28c6201427887cd064a1c6c33683152d350c964df94c31385022e2c6808b01ee13040a08dbb1bf20ad468086f500de52fc8138879100a13c43da87af2cd238546ee82710cfa0d9c1f9871b062226f210ac44705b5) (ReplayFast.packedGroup 6 0x420a2a1c0091a4e0aa466644c5801211bc37a8543056a131426a867d0b1a01bc3da8597067e3b2c07c891312620c3c97d82710ff2561a2cbcc0d234a30522c6c6f50a861634262c223176e323c64284c51d95163637a84d509af19f426b454398d2360c6cb8d790a6319f48d24529a81200ca25cc043006613bc25c816f188d12e64e3816f197657a401b84b901720d84af586f509aa135e67591a519ed13561118d971c0637ac98d84c580ea243a25cc361096b17940ec43eb8b8a14a2142c4d50ccd036600482ae808705bc02140af889a03641f5961d09bd010e019844f0172010c057800901da13bcaf680a5174e30ec61f8c45018209740468f48815f010c01983610bca57ac26b81d925aa30ec6208c45067609cc2e2918a808700ccaf480b90342113c37a8285001203b405784b52bda029402182f9097217142e48bca89730a24060833f095a342c1f48ce8895b1a04594814285f32f042e48140815f002407681a10066501c05784ad05f23a1c0608cb3197a05ec7f242f9977e017499d8bc507b22f1a0edc5c50b922fb2021c47710fa076c71a840b00864d6c17c811f00b63b342a1928b2a2e225a142c0332bd2006405c844f08de1bd41b085e5138e57ac26b81d92bda12b414285c50e2e32e40bf8ce907b233d2142d0c504ba32cc6748ce50d020a12256ccc7195e333c66284b9234907668cf960307760762144cbc5178e2f3c223836707e6097429341419782333c1f48cc48173217c42a88d908225034036881d10f2225a057c4e50d2a1774a9393bb27b2558203ac46f2c1d00f612e9084803300cc03a80192bd2595a00cc03d00ea31dc01980af00320aa469a40198dea00642388dc90cfa299cb5489bd017236ca057c03d19ba01d6019803d051202bc25786db0d5e002423780e90552165c29882b5067e3b2c07c89131cf201d4037893110d61fe43da84f1061e09c43d740e982365972057c03d051200240578bb70e0a00cc623844d01d219b40a08c5b2a6a4884810811f07a250aca2d8760828311bc37a84051d96172c48a84ad193d03a6623968703f2316a057c0af0512002401e803301d219b4340867d0b1a13140fc814081d302bc14480e8828335740a08d54898b11bc37a84051d9600642e18915098a38822cbcd270032365a057c033051200f437a846f179a046c688867d14ce5a844de886b141602bc2488ceb0bfa0fa225ac5dd0969163608d8c2e8a5b21f42964531abd2123a144c03d0066271c1448c771a6a1634298428980660a242c6c16f0a9b57a4b2e42898bca00cc4e3803d0512316c2a684d70d023552144c0330bca0d8401e82930b1a135caf48c9f23be0a222c6c6810cfa135caf48e208af3516c878454d88de17941b092990ff220ac53f8304852711bc37a963b25321c7407987f9137a2a442dd829324dd14c61b0854d0a6236ca2a6c47305ee3372298d6a9035e1a0479d8dc30ff21c92296c40b0eb112e66658681187512561e9900a8173102c05c4433844a1c14375848d1c9a159430e43d3818232ba025c4e500950be643e840b15824d5214ac5df2ac10a4e239840b2b7610b479a42898dee1c7c4de82430bca4712099c7052b6d02e602092e5009500f6019844f09de57a401e866d017217142e4933b06c256ec977940d02664684037945b0f6a43c213ec433257104ce0bf81a12126425c14482950526424484f854d1ec502e627780332bd200f4067846f0dba272c3fc813304fa0aa4a3180b900dd09f6019803d0cda13bcaf480cf08de1b744d6886b05f204cc99d80a504f90be642f8411113109f6af4853082671b7427780332bd200f4067846f13960d842bc403d806657a427786dd007a170c2e285c9026630a45da86f514ce26f45e582a900de2f6c278804a826714b41b089c72bd2113ca0289af253221ac3fc882b10521ed4036885510a206840bf84b9213a10cc24a403d80660f4c01e812b8552518c0378805017103a6019946300de0aa423792990ff202e63da870509e204cc17695eb04fa207c05c403d89de00cc1e9844f05f21b7423792990ff204ac23b80a52d4221ac00480ed2bd202bc0d095ed0ec24b9401e8577023e04644f5840b00860a0c2a193552a36545c02d404383b6010c07440af889e217c0f68411015d04ae01995e909de113ca0391250256208405282ed053744c47be829b21c904ae0199407014e503487c812b0a190be601984ef07a6002439089bf132a2614af486dd0b1a0aa4a31806f29721f34421859710f21c844de8a0b08e22aec27d9485035203cc3fc82f88b2f34cc6288b791a6d163607681ff20150f4e296858d07a5163e40088052c06467c428802e8b1b0d8436e846f0af24a62296c361297214b489543d3889e0d84add89c70e4226f491195e90bca07b40d0909b187a0f4c0bd8cd48af31fe42f2882b0e5647149458578819f033c340867d1b8913be2ee84d68097282c9118705298a55c472486d100950c168e58307060a41a49f191ac87a734dc98d8db483ff2f0c0608cc2806f1a04b32403382de07fc45a811b2cba07fc01b84650066170c0f684d7188e0f4c0bf86811c6e27244b08a7719d5022e2ee808a817718ec05d42f189de0bc218bc465062d0d463798350806f15a401b41418d1a05021e8c3d125dd149633787f683f3271c0fc40718f32)))) (q (q (ReplayFast.packedGroup 6 0x5a433b80350e3a26fc4ca845b2972409ca3288431a76576c6a741698e1635440b4802da97e00b20b4cdbf0bca11c436e92992c761fe418680f30b7601bc0b484e70b8a3842057c00f06c21134aeb95bb03c242b41b0926d08ba029c12d8361281a49b421a80af089a56ecaeb868103e606ac7be87bf1d8215e212dc6dd22564a6444987f907b1004636e800f00220d64a0186f51a0a096c33b81110e3a26f45058e4319e620242f287410b7658543929048852719b40b240118dba003c00889c71a0a336433b96a110e2587c67940118dba1bd412d80110cee00cc38e89bd141609ae01a8e431969096e6828cb7006b11c45c3401186c21b7465f8ce10bca0a4c33686810cfa343468b87bf0e4a00443fc88051e7600d40d7889f081633ea078c0f10c4508be8b2813382ca00de3f387dd013900ce1b095ea803322741f283e30f6a3bf2007c00f055200dc64b88b5001e00dc00c800918d22edc1548c97088a11941a5848b188e116c4ab8a0b0dfe21ac37a81330db6329464b846511621fe40194133801e0aa401b8c97003200246348445176e11941a5848b12ae282c37a92a707ba19b42e580b1193d03a6428889481b311141354019806e003c00c8359042e31a41548c97068e43e201bc037116a006400782a901d2089408d94b9204e116c10b96691c2a210c4288ddd1b1619f4223817b01b237e423583f3053e0d9c6a686bd08fa096c1598377087d036600c80e9042e0cc4157403781d203640078133003203a412d8465054e0d64213811b00de409c403819b093e1c9401b86f5045e1b6c554449f87fa135a213c019066203a2153d42701d108be70184a91ab9066e22284431af104ce0998009055e03a2099c2a9001e00640998019001e0aa407486f7066237e42b18911244625144de8a671c2a066c6ee822f163504ce12d8d4c81d3109c45a842701d2003c5e68009199a0e7c00c8133049632ea099c6f708c60a9c56b8cf712ae257c43e922313361c8c53381a902663442074c0e9116a109e154800f1a0103a600c800f055203a410b811b084e044471a8d01073e344467b86f508ca19f424f44278236006410b8359001e0aa4680839f1976344437b84a914ce109c67b44d787ee374a213c9bd0c7227221cfc44519990c6626b8d10850b097416b425587e60e7a0eac44508862f9a095c3572bad003e00c824b001d028e2138384801f003c05182a918ae22d400780a30552315c36e812b00122ea462781b58b920b4a095c0a3001e0064154812b0dea315c36e871f1392258410b8c4f088a0c5c61c902706624bca095c5c502563162051c0a3116a06d4004800f05520abc62141b5814622d437b800f0032085c0da81d50b8a04ac64a41d58236326400c83590dba310ca5c806f1086201c3928c952d36528c259871b02ee09544df41b580320d640da85c32bd607520dac01928ee1b7437b812706b211d493681b50e360c6422795e92bda30fc624867b04ba0a146224319a4da30ea0dac47104460c044de89bf244624dcab892bb00ce51dc61d8a57187e113caf495eb088e124c6248c4107da09741b381b512960e1415b817d063216fa051c00f0552028c00485310b8a17242778bb48a631bdc36e871f055e27244b08c3b174e2b5c621452d86920b6212bc7f904ad003e05182a90a5a003c2988009055e03b42e480c11ffe02241a48f471ff213bc4d44531801222d41578cc88a5b003c05182a900120abc24ac8b517910dde9ea8376801f003c05180d8801f028c00480ed001e050624a8bbe801f028c36e80190dee0504533871f0b92003c5e741418dee028c00480ed003226f49118a0b2556046c8058e492ae221ac0d48529073a05042e4850c8a532f1c0608cc682831b741ce814101821432293c80904af0d6408a82568663116c378835900de201c3da8279066220ac0a4823689ab111c12e83ff05ae1094293443386b201bc40387b507b3179441542a1888a3312051c0a3003105762228cae81470d6408a88090bca057c0ae82a10e56011c05142a1822a0a82154c84f00310a7e37b8530850b17c486242578bca52220eac11510125222095c11510120a82077c15d02be011c07740438bca4312019c705044a17e437584330cca198476c8e4d0b4e58c200cc0190066010c63b86f52bd202e46e496571b4e19f40958bff19ba0aa40378d350f6a21e48d28db30816227434a963907d104aeaf48dc906c2271caf58d35234a36ca021c0332bd2006437a80430012095c0958bad18c631e40608c3d0552518c03787cd0fce1ed443c829718ea1a54275852d050904ae0ea812b0065075600c82570dea00ccaf481d484af17142e484ef17f9075600486dd0032033c38d867d19bd033e4e188f317863a346614043806602e4af4801909de0d844e395eb02de30f406786f50dba010c38d85c51a6636c40bf83d91b49010e4de922319ae4c6c65840198032010c38a86db0dba1b64019854d2bd2560c154848f194a464426a847305ee095c257415589ca11b411f823d01e606a42dd81d502aa0a7a262c5e501fe20a225cc6950a59010e25c804308de00ccaf480b90a5213142a182b50aee0aa4a5c8c5b1aba34f46a388430cfa162a2bbc033008612e405c85292bd213142a1844f00120684af68c47197611dc2bb8ceb19ee34440bd827304ba) (ReplayFast.packedGroup 6 0x11bcaec42018b921252051c26b048a07f402e86f50cee1b7467380a319e621c40d984e107e6251c4cd89a512121c6c48d864d0406171468184d9010e33fc35095268147332467384470cee1b7423d82f90b8a33fc0998709022609741ff8d03049a05ec0d48201120a242c49b899501460c1217cc6770dba1c6c4df8995124e339c664825d0bca431472b947327d24fac9f2930322ca20b468183390bee05ec26a83cb0afa1842144c28909c2149c6d142898a4e36ba135c00f048a07f402e8d04819f105c44f405da042271c13586f50cee57a422786dd034257b406782f90512172402e8bc5178e0fe412e8871210e423c445908885131bd433b86dd0e360ec414440cfabd2068437a86dd2bd6102c19c835705f2033c2e4805d178a09741ff9086819f1b7437a82f90cee1c6c4e180cf11e60ad474686770dba1c6c4df8995124e01745e78bc50bee1354223825d0c2215f416a426b938e03b422795e9001e03442e48337011240840d095ed04d63fb47a28fe7014a151429d852f09f21efc7f78fe91fd63fc433e86d324a22bf20fec245001e1bd40fe8d05066a078465b86770362429c67988710002222c1fc90a2866b32dc83286770dba088c0d8847115c20fac55d890f122e2654182ccff19ce04cc1828d0282674594350813285531efc41583250fce03fa0fec6f52bd2113c00782a9109e501c0f081fd066a212c42f841106ab09f446c43358dba0cd45df8cbd196617241f441fd81da1b7406885c9066e07f47f98fff095a17740d542a9abd20044007803321d60aa433b8335197a32d465981b309c24d5c12a43358cee1b7411181b108e22b8455d890f1222245c4ca894511960cd46728ced10e2246a19ac4e119f20c162fb817b066a1b02154c03303c257a40d08cbf2bd209ac01982a90e2e1a0433e8e271c1217c40d7906c855357a40198d1719de469467d42a789ce0182150d54306a1091615486dd001e1fbc8c8919f2342580c43487db1086214418286f52cbe0a9c150871b048a26fa150c5c30b8a17241508c1d01fe05442738732848b1b74673899504890c168cf88430fb621a48d086dd06b60d7412381d90846029c2e186f30cee223c38d94f5137a26fc3fc8a0b132a22cc67295db19f10aa618282a8863710d4ae44305a33e2144b0187ef28c61b741828cb70cee1b740d8847107d62aec2e18cff0f7e0f3a182c6770fb6464437487ef28c61bd412381d90b861c6c4de92231282267c5708cb510e206cc27083c11a7d07661ae81d885531fbc8cf88512c060a9e21182a186be131214fc6f316c9051e0a3925a84db3a946c0426b99de05ec68b414188ce0502122d5db1a050046122801104d609b481386dd0cee38dc4e48961165621c4232829f23a6331a14fc36d0dba19dc595886b08aa101c42f9575075245bc44b426d84d60914008800f204e1bd436e826d08ca474c668426d92ae257c505899b0dfe38dc533886b0cda059468b426b8fb60912128c0bd0ae60c6a122c011048a07c44e4896109a626fc4c2800f0902049c03e86dd0b920b4c25b82511a3e331403794b9044e1bc4a5f94630eae210c6bd87cd09da05dc52c80bd01d61614301855725d109460f889c912c2134c12891a1042e3352128c1f113922584271424580221b74007824504a219dc135826d1c6e27244b0846523a62f9a136c86923421432135c6dd0cee38dc4df899508ca4a64385826b04da01bca5c94bf0f6a210c14884451af6550ca5e429188ca4a643fc8b2b10d61bd43858aa9254e0fb419c889d0e4a1ab2136c6dd0cee38dc4e4896108ca1004150848884d71fe43f7835f042e21a48d08325104a1ab41828cd484a3091406882510cfa37c4a5f8cee84a3119437a86dd1c6e27244b08cef234235f425184451b562aa419883b6848b134c4ab8a0b0dfe21ac37a83fd08ca1b742218aa90cfa1a0433b866d02ca345c71383b300dd07de221834704ba55ec078c4250709004600881f7055e07dc00880f101da2f248e48cc883ef46840fb423190be08c20fbc00f002203c403e86770e162f242e484590fb61fbc43481a12256449445290810d5a15144488f7d03ee4412119c6f129c20f7ca51414187f210f2078c01101e2059c15740f18022113c12282330cee050437a86dd0e3a26f45058e4304a217240788bc684a308cc36e86f50cee1c744de8a0b1c8609140a0826b04da14a41288cc684db09ac07691c9089e1bd436e95e908160be41b692bc84d71b7437a86770e3a26f45058e43178e113c078c0f104562f0a078c44f0dea19dc38e89bd1416390c5e396a110d657a420580f117822f14af6829081e30db4078425babd236a2122c35d08960c0c0a04233801e08ca0a0c6dd001e08cc01a824501da0502122c00f04661b7437a86770e3a26f4505824704d508ce06884230785083643889ae83e72d0ca3140d388f648a412286c301a5078e2f2806f0f6a075e402882a815f0ad419d8284805b04447bb8b7e80231b740078011015e0d6437a802d0cee1c744de8a0b04b604447328b7f0d86034c0f181d188b607ca069c1d7041a074406989cd02b20124119425b82d21b7401a8e430662350a016c16906aa05a436e870b066237f401696a882d30d6413640af8022003c05781692c3e29545c181e3085607ce813946525d6528a0b4c6f50dba)) (q (ReplayFast.packedGroup 6 0x8641bf836d06b61bc4a5a845b29c212341968d4086ff334c69686f108b65384246832d83060cb21b6c36d06b7588c66042198016086400581c120ca33c210cc21919a60706378845b091a496c0e0820728c61f743f3806f081a0d6a10cc36d160600dc1fd8218806f10348b280372b1d08661bc833d1a36097420686fd056a110c11184611a321b7c2fb82190bca43141bf82d5202224944c0856d0ad645842c9915a86ff0dfc1c54219881a4fa472f8a0d2bda4fac9f28219085a10aca9d94871f6a343a1c5d0c50af645821bfc7cd28e60b5ca3d90c5125615bc3bb436d8de2116c246925b040e070405e81770886518ca5c87cd108652bc494893906da0dde12e838a86db1f9c3ee83ed00de0d6e04e95fe866b0ce4af843198bbe057a182c465245d0be620681c1043d0a5634b829485ef30e40dd8c4081072e0c0898083272e4edc91e415ba72e48f49db968b00f2056a168c7b510490b1e6208871189509163718244855f005416342a987f630fa14fc34d07ea1212144c2d907f6249c88b416f86ce1a42005d309001605bc0b38c4c82df002c427800b02de31840578c4c82df31bc63e800b02de322c1b290eb177905be1118289192601d44878c4d1d4a05bc6564289888e0ad4239833b04ba3134a3182f70f9a2ef41d382d68017002c10b8288852352ecac142898016313421982ae801731f464e8ca905120a4464982d1053e11141f78367049a31344ac94632972249c49b800a85233274148846120ca31bc6458445056a0cf4626946301a61f345de80c1075e55da144cc9d18c20a2464982a905a30a4463742a98446093c14fcc8b204e3132127c33d07de0d9c1274289993a0a24148d1a118990a268328c6f1916111415a833d07f609741268c4d12b2518c493926a850b57cc4ac4245a7f202da119c3ef1881080615d8479094d07f6143895683b32e9c0608c3a836319c4a8a419b88ee08ca07bc0f70db61abc36c81d90022003c0d883a32b0652fc03791a1015e37aca6c96690336134c1fe88b51d6e257c77b87f91336380c56480d30b8659842e58e212ad6531c25d953e836303dc36d86b10db20764008800f2b0652fc6f583cd091e19dc0d88ae108e238cc911887112ae380c26992012cd103de0ec902703b2116c07b86f1114e210c8c888b50022003c0fe82850cee52fc0578ddd1c2a05ecaed8993133a250448584e11bf2034c17c41fd83b21bc422d80f7114e210c8c888b5002207f433b94bf040248046ee8d4d1c2a11c41224201840234f46ae8d472bb613844a4899c840306c45708471051237ac1008dd2851324444a2890f132a576c2708e0283fb22d40ec8011001e07f470b40f783b2409c07b84650dea0044a5f806f23421ed40cd82890cee100455442898022003c1798e2b0cfa0a4207bd0270022003c07b8285053e26f44df8a0b132a390c1448df9015f059c0574289801e004414294bf2972480470a88432bb63772142c2f3138e385a07bc0f7006a353469e81671dee0a146a340f788b60bcc70b8ded1abe0d840b3884f093236646e58473088e03dc70242859a9a349c239840b05ee0ffc12e8bdd22ce0224ac641d98022003c0ec828506fe597495788b519d6134c77b839112be33dc65d899b08f62b2409985fd14aa2f32142c1d9116a0764008800f1a2619dc14f846516562724438896119ee29dc9768cea83b3004414482a900220b4414282a90022076468042f9840a307a0ecc6770de600444e395e9089e06846758bcd1a2205ec1f483ff040a170c48181d912823334af684e104ba33dc205908685a3408468042a980220aa4168827d1a990b4615482850cee00440d887db255e419413e8e151bf217dc23488711c6509f646c885f08aa1f6c208827d10950aa60088cbb0dea004468095e928120c62144c54d1a010a1600780111a2501761fe84430909004600888b500b909ae1ac81110bca2024a7687252d050936222846115b909160bd8b10840321c4a8a414186ce0502051c33b2a810176122805d01460aba0e8c1b310e20f02051c05d0146052ea7081d11705034e037875508b611ec11280d3294605b455040d382220d6406940af88ee0bdc15740a380ba409c122805d055e091402e80a3001e1b741008677015e52e4a5f88430296350c6a78d3b036609549b295da82971b74111847115c2243c4888995128a0a24126814b1bbe37444388b188297265403a95db1bf502be007824500ba028c10086dd0de2116c0379463297252fc19887cd10863d340578d4f1a4634ec69884472bb60ad44cc892b2c6e0a12057c74b0eae19dc36e81b108e22b841f58abb121e170c4938995049a02bc6ed82a92ad603fc0a594c6815f111caed80af1b7909366ba95db1b19080637a8d511b1e37840379463297252fc22387b50f9a210cb2f8e1b234a05ec6fe83311b7e0ad42f2880510560ce412e83ff2c25028e81395e924021bc403787b5055e11340b4836101464f220fec44d05e60d84add940d02d257a403794a30f6a028e009827f0af1017612286dd03fa017437a826b0cee028cac192af20ca08045e48d0319e6172443881b30e36497c1e042018cee1b746818cf310e206cc1e088cb14222704459871b0ff2170c16840a384d619dc12281fd00ba1bd400886dd0146080438d89c311e62f247468cc88407) (q (ReplayFast.packedGroup 6 0x19e4718418784ba34b20c2cd2d04ba35020b6c6fd03b905a618d8498803f007c082c35f096900f6a6a81850209007e01e92ad003d04d604b8134803f007c01e902719a5007e01e827d003d052637c81d0803f007c0b48149007a560c361845528ca409c6838d191cca05b468d85e503d905b61fb86f910e206cc1e089a712923bfc1e24149803e05a401e90272b061b1c36190651a0e0fdc0a4945519c505a601e902720ca33f200fc03d2b06217c0058161082654ec00f80838bca020a00fc03d20ca002c476816908d6217c209953b02c21154a32801f1ac238b47178e2502b706ec43881b0803f00f48139065001623b40b4846b10be104ca9d81612b061154a32801f1aa6387c70e8e130dfa06ec43885f70ce2192c4d389170bca0904079815a82d337fc00f8e06829309344ab92232a0a33f206bc39705c9030e3e880c280bb0d644048a2e807b017401e8ba119a500f601e89ed00ba36440f4801f1b35017602e8149004f1fb437688a310a25a8c3f985ed0b2a518407f80d7004e208a0a4c03d13da378c0f4801f1bdd01760a4805d152e41620a4c447007a27b402e86ed17421fb408b95fd1146210c0a484cb2b1205b46ff8dc106ce0ad412e94828293017437687ed1146214482c842f17421fcc01e89ed1a0e17b40a4840d04ba0fec8b380ff266a02748b1405d807a27b40c381a31a0e00f44f68dff021a05a402e41a3830e00f44f681e9003e381c68a803d13da04341ad837e830f00f44f681c11a0e00f40e089ed03d2007c68a4169a8c6528c92d87cd02ee02f4a4d41499cae166a083c10729bd04461b98187286d033638284ff019901761c58dc0807b00f40a48cd2807b0524678811106c2271c02e81492bd20684b53800b08d657a4adf836707e657f42278cc1035e55c448795ed03ee00f20acc361014e52e4037888f03ad017602e8cfd02930444af4836100ba1bc40b493c9005a52e40538013111e09fc87841118222334c0888cf10222341c0d1811100ba31341fe8149023651942178cfd06ce346c43892df02b21fe419c833d0e4e338a0a4c05d0222052462641a38222341c088805d1dc205b41ac811700160ff40d1827b0236382c0f08417214509ee1b383fd2bfa56fc13d81f7121e54120fbc447126e0b2c45f41a380ba33f20a4c3fd029105b6afe8cfd049e338a0a4c417034256fc83941118866052ca3187dd297e52e422d822500ba11fca51839702da10fc15781a281a7528ca7092eb17050176019805d01a6341a02ec05d02220cc4669411786b21bb43f685ed0fe60b84451403dab7e00f2088c0d319e2017408b81111c6a09aa08bc05d01a631341ac83470291034e198805d80ba341c02e8d911bc609746e0833b193a0ffc15a844728c652e4a5f87cd1086387416b817b131501760698cd301a631342008cf1068e045c232805c822f07dc3f996a304d2068408b41f792b2249c1a3825d03ee45943e6957b056a338a0fbc25d12b6241c4ac8937124e4a840d095bf19c6345468c81f7056a3f0c16a8d0f0af615f42f88ae52131052613d811b0291045eadf906e81a72e84069800b080201bc3da811703af17940eb411788ca52e442194630f9a52fc5d08147103e204c1558d7f1a5a36746cd817b0dbe2c4408b8d9e85570ce4222848512b2249ca51925b02ee02f4a5794531b590a468828001115a440213dc1a12b7e41c212bc411089e212c42f835483fb07f425141498292330210cce5728e6167a072d57b01ca0b520f9d47125f5057e15a84a329e655ea0acccf11a360aac67e414988c633c468d83c71ac500b622d945a803f002c10c801f021a0a44678401f86f2002c10c810d03e60d646698cfd04ba007c6608f2b16fe11f40168d1b038a0d1c217887128ca57b4184815f04ad0436378845b091a496c0378207100e043413d401f86f207cc10c958900160de41ac801f04ba0d1c0a4811b0d32057c08a815884af455c444933722a9057e68c8097013628342688d0f096645420acc15902be4c0c2f88f8122a6343c9d996c4829333f468d8871037623d44a28a1104ae22ca00fc3590de2116c246925b00de0e8c00f8207100e052413dc27b0b690e8e1bc835908b6516c7e041f384320d6400581f3081a00dc832830999a63464678825d068e0fec8a793e91cbe4fac84a91b30c1a46e2061c0c3063d07ce1ac86f108b6123492d82070126043413b81f302bd0866005821906120e2e6db8ce306ff35c4378845b091a496ca5a946302ee02f46d687cd29410c2600581c119c50866005821906120dfc1b68cf108aa104c42f816104e65194a9d8d1b1a32343c45d887109660fd48eb949d23250dfe67e94b51bb10c26005830906da334a1bbca9728c90c461b3894d129e22b44a294228613086400582b5067a110c1c5830906b633f4660836707de09cc1888925126a0974ae382d710861f3454b88a486b7110c1bc86f108b6123492d94b902ee02f4421958906b60dda184c2b5067a110c230837f19fa33041f7827306120c144ab8d1b125e42bca6a437f86f20dfa1c5c379047611fc1c582250de2116c246925b28c652e40c1800527850e2e111824f19f90dfe378845b091a496ca3194b902ee02f43e688432b12517a1b6c5e50de2116c246925b00de13d4103435b856a0cf449d892b065b25b416d42198016) (ReplayFast.packedGroup 6 0x562c8b342a385461d7c8c2428ba3c245f4152828b242e11248d643cb8db614942fb93848753207c452414b8fb6052a126d57314b1052e12692ad01ee0de40c99477116a052a1cec8b519350936957902707524ab407b8591073a4194007824d18950e7681392ad07521bd438e89bd141603dc1bc8193076e30e49cf847105ba39240d4886b073a31021e3d299135e53dc92682dc849b19bc12643c598ba19bc62f43c3849a11c457a43a381ee003c1d1835487834e7c67c43b7801e312a1d9c55f165d0ec636e8c46875f154c2aa935f1cbe5a5a042d1cb010a473a1d4c3790496064e13e8192874f1d3c3a5887e872f19bc652424d872e31720c9c193116a064c12682eb037e00e41d492af08c21f6c8139065074e0e5a1d4c1bf03260934175803907524abc62e43a98a4a27244b084a30fb6313a1d3c6db0cde0bdc16e43a3a73e323a1cbd39f19210bae13e82ea87175a9c007437f867e4bea1b9c7b5102e20741adc561005d0cae0588d5485d706fc956832b06b60dcc1bf90270826217c3ed953b19a21b7419e82eb1a190dfe008902718950dce956832b204e344a1add0271a090d5607b8ca686574ab40b0800e83fb333467b82b503f90c6e15a833b28dd05760ae92a6861f1b6c65e42eb8b8a0f72132c0f71935096e38285d925fd06fe01c815b1a5e1bdc0df82651b460bac6d589ed17ee0c3c18d8da70dba172438d866f04b50c6e0ad82652d4e368a187c15b04ca368c0df82eb1b5600e469789bd24463a946d0847328d23352175c1bf02b609946d1841505d23352132c8b502b609948d08cd484cb056c1758dab04ca368c01c8d2f037e113caf48da90a4a26f49118ea508123682175c15b19aa056c1328da3064e06fa132c15b19aa056c6b48445007234bc0df802d04ca2fdca5294592946496c6d49657040e024c1758dab0cde0d1c98042eb8d32073410f83d10ec10996222803902b634bc1a58b8b1742369a0adc1bf00720994175815a85f719ec2e5871a82b71064813885f02c2419413d95b919c2335c238815b19b509eeaf48cde84cb1f6c0df803904ca32c413d88b519b109ee0b0906504f6338214bc5c5052d09ee9cf8cd684cb52d40df421b8db6337a0dfc1bf18e209ec07b41bf849a0992057d6a701ed00e610d80af13da06fc01c821b015e0e4c673421b843606fc01c87512342339a10dc0af043600e40df88c119cd086e0578227297e528c3788ba129722d3492d818303ca214410cc0b529aa180c97440af807206fc10c96a701ee02bc61f421999ce32045d080f6837f06fc15581bf0072230420994b51792217c95692af11b254ec6808d030fb633fc45d85fd199203b4b3184b30182407c40f902e838b19bc33a8e0e837f00e48108193849a052e8138c42826b13c49fd40838cde312201ec843114d00e601e8039010608641c98cd4807322d4041803d0432044cb139623170617940df81c505f600e46778ce503263312084ca55086a2e0c5cb81090269020e01e8219010603dc0a58c3e8107009c10c405582261764384934b044e015201ec21b04324ab401e808301ee09968138c3c807b00f40074055900a157c13280ff00aa1324a99421b84321f6c10d4309888a0cf4aa0421b84360aae0b0808390be560c209953b0105086e45a9065255a409c07b800f187631046258193888a0aaa04bc6ed023a551201ec699007a064c01e81c9012e086a170d65d1a2206d466742af90e2390c9f6891a85570d041fa83048433086421187db08b21fbc8d088690f1a2294676965d2c0633ac45a884310a2149433785f701fe05444df87b5132a208c30785dd096633a210cc21909020abc1558bf7204e41940b0966f0a3a2fe4957807d10e222d4600866f135d0aae157821905562f9c5e294630f9a496c45a832a8557120420994b510be59bc5e09065255a0584a9d8445255e01f445a846109020aac19e92dd17d2076c43889ac855f086415782e11ad233545d094bf1b4e595c0da42e1882652d442f8cc3255a54ec290963905a50abe10c82af116a0b82172c66f0e350b8624082e100fa0b941a2946317421f341eb925b0b9202f47768d7885cb3314251895712be282c4cd8e430a4a339401b8cec85c3046c1708ba103ca5352170c34508c23314676844509461bd436d89572552282c2e5849119d10abe45a94b50902058403e82af05971b64ac142af8de6217c209834508c24194956953b0bfa1c7c95489bd088a282c7218cc685571bcc24592a712ae19bc5058e43182d086610c88b505562ebc8138ba685570aac638834508c21204157800f190a01f436e85c90de64aa461f844523423192157cba1187d0aae81387db255a2364b1683d70b92311a10cc21908f6120438580f70fda5a8c3769059114610b4a6d807d0cee22d489588911106223435683e507c6179c43280811412208a147c30f01e654c210cc21901ee4ab45d096a3116a143210cc21901ee093413dcba119a9086645a8218849b4ab407b4219868a03dc95682191392258490e84a30f1a35ca10cc0f7255a12040f682190a4a2e84b518cec843301f45d096a303424204081817e83ef0d1482d41ed8d022e3a0ebc36708ce57642d041d18be255a20e0c5f12ce506ce9818218836306c40d982a5051646ba0d9d17f0532452a0d8d1e322c20a3c8cc41a38cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4ab84a3022e337a003cac3088a118c37b82232446282c391823f00ce045c66f84a3067a0ad407d89591296249c1b5836901ca098c13088b1000e1ff43fd8322801b039c01486f70e3a0034056801b92ae006a056c4630dee488c5058723115e141432187051a2d003637b80e70e3e1c74014856908c6049c0f485250cf617444c688c513f202b44ab84a3034e003448a8a15116222bc3c98a00801b118c37b8723001a08fa056c6f701ce1c7433d8569024e1c7c2e8898d11fe1494014844508c607a49118723047e019c05682b50203088c143894b06d206f2056c0670ad2049c2e8898d11ce11140f4800d020202b414340e78052036e4e48961003500a6231815b19da03649118a0b005219bc282870519dd03664ab91d2818b118c4e4896123a5003603385d1131a239c47f800c818721ac109405b802a32f402d866f0cf632fc1eb8cb880a7014c013965d0cda00540ad8d0119ce33245578cb7088e088c37b871d137a26fc49380c519b20ad423682dd29ee019c07d8fa1048657643fe87fb06d60da41d282d701860b52062c053004e19b4b2e8015196e0d6423892990ff202162f280c480a7009c06c805308c6597437b866d01090366013965d0cda00fa062d48901de11e4083409981360c6204ac4630dee021622183fb1551016e00a830f007f005401f8cae80a719b400a80530053118c37b815b19da331436d8adb088a13742a78aa9137a00a4980405382b60c3c68f803f868e0572014c1bf06720fb4af88ce4802b23041138029002a031403e868f0bf21c1c0e48663263e1ea401f85f90d1e140429e401580b600a408480c5296255cc11a842d1e1e10ac0c886eb1c721c2412580db2452005402980470d4a04ec79c888f10a62184442962906c603fc04285ab1055016e08480d900b602542e48ccc812b03140ad8bef17ce076c09480290d46056c0628be717d6069404a8be880b70364062810901da00a40ad8111029e17f407386a3032a0264263805b04421e1431b414f88ee2f345e285c517961c24a9680e70d4609245e38195013206a41b3822107da5692088c10901b200a40ad814f0b9217f46758d010d46069467b8095838e1034a6b81110232047c04a414f818a042406c802902b62f345e285c5088e2f2c3df8bc92b5200dc1f6824b178e58a418240d981b2042466686dd018a2f040a795e90051053e0ad8cc51992110c1a68b4e81b300a4af480c5021200a40ad814f01b21a940b2886b006e058c6808cf30dba5aea0b1c1a50a2e0b4a0a7cbc519d60b8c6734129882a54042168477260e0d5c5f288e902522fa206cc15b018a1bccb37871f1392258406c801b17910366b3780d9181104a60d6843682135a8c01440d5abd233ca063c6a502c903161bb80288043031c23e822729461bc4094845b03063934160843f107652e200bc017031a05d401040298052031406a81e529aa496c22d86f11c9a02d4a51818329c2089c38483db0259035612c8028818b0e4c01440b1924e0cb2014c0b10212333c5e780d50e0e394c68182e108ca0d2c011895712ba282c4798aa30ff2175c9a5802901e6342c2e580c5027d035605886f502b633b468b80d51a0611dc1258cdf0e1254b41248cf903520d9c4388273079103560588d1702122f3c667815b19da0b84232834b034a008c67c8957038e1034505892f0dfe2a8c43587f907ce09c477d8cdf056a0a3a058d52d0162092c01c810901aa394c66c8bc9199233cc26582b5088e058c33d83d319fe15a42e480c10bba053a0b1c3670dea1b6c38e89bd12961a6479f40d58162092c08488c10db633cc03e84cb0cde0832058c70924661bd4125803908ca110c24081090162598c245895714160c2403e87090db60b2c954866d0b86058c06a85fc81631204232830900fa1b6c5e386f5034e0b2c4ab866d0cf6282c0588bca86131b6c379866f0597110c24092a71552598c1f78bc6855f390c67941a59c86487c0d34109849600e4084961f19f20694b138d16834b390c50b8961034e0692084c9c7049600e436d96272c3e04246828ce119a233ec768824e834b271c681411387de0c12084c2cb0de619bc0898a55170611740d481a5124a26f438c85c3021202f41578cc719ae33cc12e8308834b282c4cf8aa315aa1fe426c81a487ef097466143a78b9617145ee42cb849600e20adc2cb02b5095e4e48961094632da0adc15b06f2052c20983a705d600e442f83f70cea19bc957953b1aad056e0a594b50596095c1bc83a702b611b40a5841305d64abc105906510d60f043379515165606ec67943f786f20e9c0ad814b0826082c43596a087eb128ca798308874f052c55b814b296a0e9a1f5cd8d0cde363a1efc0fd0b050e9e125814b074e0c3c65e83df0cde058465f43df8496052c1ef8cb7082612c410543a788aa052c1fa841310be058483292ad04162294b2e886b074e1f741f58b2a87eb052c1ef816120ca34149cf8cf287d719b444f879d25710fa69cf8dfa8417115442f88a70d8a229444b8ef104150f7e22a840f09250f7694b945484db09b46c7415d8dea11940ae43d99a0a33fc1ebc7bf013613940e041dd95ae255c38286f705a6170c2e5850703ba34221e9cd031a0219ec0818cfe879f2f2423191d2879b0f4ca928d26854b06ec28142a3854615047db42a38546) (ReplayFast.packedGroup 6 0x4460018095022204a622281138d321bdc03782e907da1444281411180060254077801502221a640898b01091d044e5ee846500461bd41698957074e282c195411181de00540ad8d3d00060254a51925b02ee081c04981cd088a1a6410f83ed081a351c1a3825d06ce0a1408840e58bee19bc29280e5137d044622f96a4812b000ca5f8111024e01f41a580150dea111407780030226118c56b8b8b12ae257c9118a0b133608fc2928b9101e6388404a94850e421fe42e182748227049c03e86f5091e0d2c222846505a64a9c2e4969e82230444083807d0dea1114089846301de59840018129273e036407d8c171802103403787b504f221ec0f583c68253118cb308c2f273e0364037866f182a2ffc13c83c6822703bcb30801517be1194337963d254d0446a2c8002820f0db400140d988c6111425180d90a9d03ee23182230a4a17dc33789bd1302153ca64929916560b742ac855b00ce1e4c46440d9812a255a014c02901b243b2077cba10005039ea2b82da81cb2654aa1861281b71194554403f87e2571a003c5f50bee4f6c382807c8007001c0018015196e00fc06140c78dba142a061cbc901e64aec91189bd03e23404029c5d72a7900fe00380271a021b7400a8cb70dee000c079847109f64aeca7b80c30b8a24546818cff142a19bc2488d0480531efc35591b5081a0eba003c00301e600540148007007e1bdc231823f2446255c0638bc1199a1b74255403f81da03bc5df4007800603cc01f86f708c608fc9118957022a1624003403f802a00a4029803f0cda32ec6578003022a32c407282570136549c2728cbf01b6149465e4029800603cc0ad802700521bdc231823f2446255c0638bc1198a110c1a6848a818f2b5c1e74029802a32bc0138bbf000600a4a9c859480531bd4232802312ae282c45887f90037175c37687ed20b2228c41187f3295610bc4288372800f056c0148cc48007031c0038bc91992000c07691c91a01000e00a80c7196e056c0038bc90006336407c90528007175c2af8cc919ce2f244048ad9272e06cc00d825d208a000c0988f66818f001c00a80c701ce03b4077815b01f63314666844302030d345c540fb888a0d2c56b8b8b12ae33ac9118a0b02021c8c37f965d035221ac07d959700f903ee0d2803719ed03be1e6900a81cf031c0038bcd1782056c5e28015177e075407785c51796170c07d86ab04be03440d28525178e00dc5e740c7818e1bdc073800702b6041c66284431baa330c56c807d034a331c20683fb2209041e2eb80c70dee039c003844515ae37544ab8a0b020e141c37f94850e0a21ac3fc807d0b765a8c36d821b07821fb420695cb0759041e063800701ce15a4080c34b0dee111423192a715ae255c911872314161bfc0ee864300f9031e00a8caf01ce001c37a84650046255c4af8a0b13361bfc458886b0ff23c8403e8525018e32f2073c00701cd03ee23189bd139213744b08bc70946509420683351785039e5e0815b01cd03beb3780ee81cf2f143f982692bdd00761b384291d49001e003801d0187030c073811b1a09039e9cf803719e5026607d87930ff60e9200ec01d0132026c2f2815b0f7e07449328e5709ce13a4141865881b7056c6578cb1196632fc222833d022604cc65a4099803a036c003809901ce04040838111020e110c36e8ccb0b8a0496b20859d060e0c4a088c4430dba0cf42ce810984ba02b2083c6dd02b633a466285c5088a0cf42ce41018dba06fc66d8cc308861714077c3470b39039e2f2839f08ca333466e81fd0946255c50586ff290a21ac3fc95990b7627fc20680408133007400a80db013203960298cb9195e32c42e282572cd9026600a8cba803b0d6406d809906b2179402e880901de16ec00e85650f5a3b0a06dd6a3000d014e36e8cba800f001c68180530cde19ec00383d880a7001c681800701861bdc289871d137e249c4de8a0b2446088c029815b004e339c6648aaf1a02111c06d8cd9056a11b416e823f0352019c07d85e5290a5a8412187fd0ff657643fc886b06d60da416683a51a0a0b5c16a85f70aea1a0a06dc00701861bdc289871d137a282c911805306b211c4ab89485135e06a43fc886b0bca0b346828125055d030e00a8cb6812b488c505805b859e55c200dccc92c36339a003c053000e016a006c3fb1f81001e003965d001a333c00d867b0cde332c1eb8cd08037056c04a8cc4801b001cb2e800d0036344406180e51a2e036c37b871f0b86171412f8d0a81cb056c1e08675081a342c04d85f10f7e49940e88e5707f608447e080d986b24b92062c3ef0549030e37b80db0e39006e0068445000e597423186f7044607a400d84a3067a0ad44ab93012446282c3378723047e019c12788b1115e04044a587fd018902b619e83f50af6057a00dc44508c6006c911891512ae26f450a94f1284a0ce4003965d0dee1c7c2e183ed08c622c445787f90185006e006801b0e461bdc231823f001a111409381e901b614945058067044622c44578793015a252c0808287018b0dac48040ad856e0ae4464400d800e118c37b800d035208f491180d8801b056c6768ceb0dee03140064029894606fa006c1c30a4a33a414a8cee800f056c0038cc5088600344ab8546801b333c36d815b198a488c50580950cde14143828cd0800f00a400686d90db6)) (q (ReplayFast.packedGroup 6 0x52141b5836900ce026206cc10902be034c02f80fb18ee0414a5f8c6901ee036207dc10901a61bdc0af805f024e1b740ba80d92342064422194bf01f631aa0bac6dd0212034c37b815f00be049c0df8443297e03ec63c410982be003c02f8c4b02be017c62180d302be03c40ba805f021206460a581bf01b23192069c0d3109e057c0c8805f18a2057c02f819118b61b740078c5f01a600ccaf48c55078a21c4b504191938e034e0af80d300be064c628814b18a6315c0078c5f032206941988c548327034c0af805f001e317c62d86dd0296314c62b844308c21bcc0c894bf03c60f1428a40d384960644a5f80d3032306440af805f187105d61af81748323057c02f819306be0d640c881628213057c02f81091879064e0c9815f001e09aa0c9c15f00be058c0ba815f00be064661e8c43021306440af805f188e042461d419182be03c402f84c1187505d63f7815f0296003c02f870b10d2068419290810d5a08b40bf912b1f0e19d465540d382be02840694163814200e4629415f820a000a0aec8692cb9053e36e82e72cb904c6300852a812b1ee404a41298cde0f2a089c6db05f5044600782648207040c27740af83d202ba087c00f06a9041e233831a82031a040d140f78b22002a078c05f076103be087825a81cb08a41004045844e0112051c1bf1b5902861bc819280ef0de417540118ad2004202fc1e901ed016ea5f8314802b1b746664003800657a4001805f002a056c6bd844f082a501c88283f11b09005602d8003002a02fc050401580be005402d80032d4e113c1948bc10db633342858cc2802b017c00a815b1a3e000c20a8077089a3e74a038d1d1a42516c13983f123363b0414087b5054501de00a8cae80bf000c03b844d082a016c0ad802d29c2496c73f9307280e518c23a96a700ca207c97195730b0e017a03bc0770006005422780a32d4e0ca465e965d1a22142c13d40a380ee016c5e7407780ee000c05180bfa8c65a9c20a838d0d561efc03793070f52207c29b40a380ee016c05f80e5000610541c6886b0006113c19496a701da402c06080a319b9039605f805b00ee0394336866f01a2000c20a838d2b7220dc43c806d291e1b1425240e58006113c36d8415071a0ca443596a1178502fe02d8077017e005400196a701da0394337866d00065a9c07680152a4a113c20a838d2b721efc194902b106e41041dc84b910f201b4a4786c50d86152414c901a81cb5494355903e817f016c00a8bbe814703e473c407780b601dc33780a305e60c9c00140a38006005420a80770cf61b6c22796a70926028c65c8cdb0bfa1012051c05b179501de02d80770143000c22694e124b639fc983940708ea2e84032957304fe028414d407780b6000c20a844f0926028c34c8003082a113c0ad95ed160601da051c6db0006105422796a70926028c00a86db0dea1c744e188f3017e088c0728bc306760322072d68719ba2e0466d40c9888e03445e18bcd018b17dc12e8040817f270c4798cb919762e045df40a3802a056c0df8bc51966142c67540938a5233da03bc28b2d65016e4f6800280830ad44de89bf1302249c16b85750145001e0bb8183016a001c309400380b6005403b8d230dee03bc6c586dd020e2fac2e4871f137a488c2858d6b000611c44e589ad2ae24aec02087f910d606a4079857f04d900a604d87bf038217c4355802880ef01dc36e805b01de000c0ad8107012601f458094d928c601bca5c82e90dea1f343da8843081a496c05e8095017e171414b871f1bbe37ec4df8937007d02fe60e8df71bb600fc28f81f0812b21e434c84eb017e1542049c10700ee1b7402d8003002a1bcca5f94630f9a02540628c210b92142c38f8dbd137a024c1f440c5800652e442186dd01c902563798bd91a9e03042e4866f052e352c35585dd2425024e2388040807f111c12e803e80ef000c077805b02b600b4af78ddc80b7041c03b86f7012a000c02d844301261b74062807d00de0ba443c83ed0a0653c40d4895f28fa266c27581db0e3d031600194bf00b6110c03b8093020e025406286ab019204045f840c980b6110c03b86f701261b740ad8003005a118c111866f0a4a17dc55489bd137e2654a5c917d10860df45b58350818b110c37b86dd03b61c7c4e489610a8d024e083809300fa016c2218003022601da049c09501de000c03b86f700b6110c0838bef1baa35b423180c51b0601044de8525297e365a020c40d0126010202dc10700ee118c37b809501de000c0ad8d7917ce1b742e496410e3e03cc4de922314161c8c55186ff03521fe4435805b0afe01f202dc0770dee056c07780951af21b740838be70b921c7c4de92230e46000c28581bf1416118c0dd805b1ae60f1c049c27900dd01de04a80ef002a349c0498bd50b92056c68f86dd2c7a01da049c003002a02540778d2701e234ac34c801528b2528ca70925b1a5205dc05e80c9040e053c06f80931a4a04c410f40f1802a056c68f94592946496c6948177017a081c292814f0126272469289610d56069c17c8d20812b03c404a8129000503c60838015000604440ae94a324b605dc05e8465088a58f412e83fb090e2564493893701e20b520aec6dd002a056c0da8bd681b71bd406d414f8dba1714259867b027626fc38c86b90d6e0bba09dc985132a1aea098c48308a5) (q (ReplayFast.packedGroup 6 0x3047438cb7010e340c02e8cf301164fcc35f8e670bba33fc259826f0225022e47789bd027e044c38d80f319fe19bc045807c80bb009c58194d700fa03cc02e4087888e459401b80d50f9a573a030c029116a007401380418fda127406e842f086201840208cb680c31fcc15a833f088e22d40778aad0ff222b41b387e30002027467940418dda010202ec66f235501063848053023900a61bc841b00825a9c02f801d004e017437894b9108657a4014800f18ee31e417985c9010d00a602e806f0f6a0de4016802880bb0104b53802701da113c1bc95ed19ba07fc1fb8ff48083113c1bc804106ba05a2020c44f2d4e017c00e8379004e57b4af480410de252e4a3188430f9a032400780f705e601742e4806118d6021e7f0835080c317243798447067e0ad406082db125224b449c899b0e3619bc900803f1921017602f8c69088e0cfc15a825d05ae249491181f9167a316a020d5e9089e0de4af696a700be0074013854d01da01740078c3b188e31246258447067e030412e86f50b9219bc020405d804e5a9c076844f06f257b400e88c1082a502403083cd00ba32d41f8901080c3502420a96a7003a2cf407c890f00c2034c7438cc7068609cc1f88f0480c3007459e890f0dee502420a95e9089e0de4af696a7067201842ae80d30b922d4404391bd0519034e1118ccd00ea33da020ce5b0bee010438d406180c2172406c80d680c32cf491189bd1222232c6668d111a265a7407781130bee03644568d092c56170c3df95b90d561364030401d86f2009c00e810d00be034c03680eb00de52fc378845b2342528c3ab8ed9169a08dc0c194d5016a180c38493da81d7043400e810901a7017c01388c1174e3ae4012c025154100761bc80270dea043402f801d00da034c112806f297e116ca3191a10eae1d2c3aa87b5020a045408b847f24b603ac0029604822f103404e889c822b518c3e6805f00da009c355925b017a044645a8c1f052e3072069c01d021101b601388b517650076086805f06f2009c385844f2bd201b40b3806f005a53643ab874b0f6a03245d68ba9001e2eac23682f3088e0ad400e80ff1762102c43d889d0d5a0bc4a15956a819301bc3da8029882a00a2036c027177e043402f8027174e009c5e18223004e043425795e9089e1bd4236806d01a2108c5818699179a2f3c5e38bc100ea243c4df823d047e06a407980c90e3619ec5e585dd02a903262e185c52ac22f2a036c46d2bd2009c0368bcf01a62f1a036c0270dea0434af4863d082a088c257844f06f2091caf580ed067257b40888bcf178219bc064825d0e36170c2e28bcb07321efc355853710f621dc80a92e500da15ec0d84111804e2f32086cba12d4e04260138494820b009c45a8c2081f7009c45a8c1281df2cf407c846d03e50076111801c81b359740e9866f2d3a3a1c66740d7866e233466840cd88860fec1a684848137110c1fd917a805350249828ec10a69009e013802913da0e2a014c027005227b4b53805f02b2312a03bc6ed0b2a157c07780cc809f02f414b4027916a009c01481170222009c03b804f0052341203bc5270d322c1475881cf161a21f43df94cb07b9013e0138029022e04340884027809e026c013800e809f22d4082809b1606013c014807719ce026c581804f19b2026c581804f1992026c581804f0d32132c9778cf3088e0ad419d827307e23acc188404f844a013c22d94b928c6496ca51847f01ad026e01388b50052017c1ce836d1a0900ce28986f3196e340c07d82e4805300a44f6803328ee0282019c1050052213c06c802913da271c01996a700be026a069c1bb10e2396204dc63d1872310461f8c3d18760bdc163822301a5017612e8cae8053179406c8029255e22d468192ad1a02017c621885f082654ec67f84b30b8a22ec105866f25da33cc8f78887055632dc0dd90b72536083c2664029916a00a406c805d2d46010a02ec02901b2144c08280430dda41643f684411146210c6218ce71a060424aed812507fe50ca021c05f188500a601486e923221a9401b80430be21efc04d967300764d7c32c404380521a940b29465086245943ee87e7006e2174b5186e9232218f49d486cb0da217ec09c814d06ea49fc3da803b00ba1c5c33a8ddb1b120974021405d8b6e207c1294029804e036402e85f10f7e026c0829569276200a4681405d838a036428986f30c7a339c6808d0319fe171425985f70e3626fc4ca86110c1e0e0c1bd85e5020a01748628cc91cae3364788820280bb202402e81152d0504960bd8d02805319bc01441099992097467340fb937a488c7528cf281b3056445a86f1232210cc1b680a1005a2e8402f946329721df46408c67192e01bc42885e503c603fc0a394c704ba5afc64a40d387e2075a01ac6770de61c744e48961006a134c65b40c5804e0212056d4a5010902663f6886480c7018c042c15f010a0d84007805f0132078c6254099810a0d84af5808506c2034c11d815f00be0e8c36e95e9078606ec0f18c40810b0264219809906b2085c08a88090109026608480d302be052c37b822300be026464b8111190231cc36e91a1297e078c6338c990672111c062852481330424069847102be052c111800f00be036463d8c89021e2a1c22186dd024a468463684a3056a02b44ab92231416252c39192bb0dfe) (ReplayFast.packedGroup 6 0x1c24d4067800e019cb53808b01261e340ad8003034241648408441014206fc29c8cde8143001c37b80f91baa030c829409380ce022c003878d02b6000c286408b9742019e003805f00ce022c5d38095018e024c087409580be30f2045c0672cba1bdc11180070006108c22c87ef011602544528843226a337466f866f0bee15c40944095800e597400480c72d3a5a1a045c0671786001c00187ef08b2108cb2e80092c062294428808b0cda19bc33a8c2902a217743df82a6811711b400394f705ba26bc94c912b0c8a0c34355911d13fe4392033c009000e017c37b822305e6021c07b84710116024c63b8c7914ca17240f8866f0bee01bca3189cb135a13ec55d89bf0d061e243e687c310da019c07a81b7130a265412883de8127001c02f80f7018e0e5cb43408b800e017c07b847100120bcc05086f704462ee45db8bad175e149433785f72342518c7d089bf29ee1a0c5d587cd060e0c2c493899504a20852043c0072342000a038c4430a31004602f801080db4a9c2e4839680b7001c0b58002808b002403e80070a4a1c7c61085c91c29009e00380ac802b001c0018c4e8013001c007800900050046003815b000631946428c531d0e2eba003c011116a001a008d027004d001e0138007002a0114008805b004e23643e6885f255a017c9578087002234046818c4301821bd4209953b052e33fa022d19f0fde01141a98394802b22d400a801103f6009a003c8b5004e001c01c8015002207ea013c8b5000e01b401c8011042e009c049805f19020084045406d802a004400388b51a7500ce3e684451d31005600880150b8600cc2e4806d0296104c956885f2a7622d425e406d8022001c013804f116a3772027c78d0fda03743f9801b10a203fc78c4033802a1c5c008802700e24bb481392af029603ec0b0841300fa082c435804e802b00440138015255e052c976902702c201f400888b5047600ca00ac8b50116518c3e6800700220254a5f805f002a085c03680870dee37746408ddf01820a5c0308dda812b006c00a406d8022001c04a4015800e00440438027037e024c03682c9234221a421180150cde22d46ef406d800e06fc0498087116a01b204ac8b51ae9024e5d0808b8022001c45a8ce6810f00440389027021101c60088007004e22d4604406d8022001c6ee8e871ae9013e234802700d9004613e804f2d4e017c003801118a6058c0958c3e8023106c008804f000e5a9c4608d3d0b92113c1948415196651a49839463005a11cc032881f25aa14ca008c04f2d4e001c013801111822f5a027c27d009d01b60dd9515179d013eb53805f000e013c008800f190a322423885c90dba57a4643866f03a62aec0df81bb06ae57ac63f404f8836113c194804f005a0322027c04f000e113c19481bf2d4e33147438cea809f106c003844f004e0ca40df84152bd25a9c606823b009e51a4983946305d202fc23994a324b6207c1798c0b180e060cab982730b8a06ec13f81e72165013e0038027178900460038027175e0044606401583a6053c00a404182962eba01bc183044e1c24096838f055a02d40b94025835e01c200ec0251699001e01b801d004e001c5d094b900be210c03694bf116a003c03e8c9700823262003c037003a001c00d805f116a310a01bc01d000e085c01b80871742518c3e680610dea22d4a5f8d8b1b1a3624027925a810f001c00e8037116a085c664405b916a332201bc007042e00740138037297e2e84a5c946300de216c3e687dd100e016ca2b8061010e01f445a96690dea12f40e2871b137e249c296408780de1a64382810b09e207941cd406180c201ba02dd4630f9a2e84a5f8027020a1bd408a925b017a044402d806e806f001c10b801d004e021c076808b006e22d4b2e8d031a021bd406080930cda19ec67f85dd01a5024e06085c90e36270c4798b8119fe1aac58a40378116009c0038217010e03b400e811b006e1a9403e8165049621ac04a80d32a4a0304049960107de3402069d0010e2e3ffa04ac6a502ca5194217842b22ca202440f881b065e0cccad48121266d022e00e8108810f001c00dc0dd0fe6214404f801a8053103404e8e9e803b213c003c8b5004e001c21186f3005200748cf87ef23221e3442194630db21ba4b0188511a0619bc2fb8d01053a01764df89950c1e12cc0a880ff074233fa003c8b5000d01062e482a0800f00a4003801d004e1bd402094bf174252e4a31806f29b236f402f85671b76210c3e68c730b920a5c6dc8095054201f2020c00700523362003c029008201745d0805f000e22d46334007916a00a402e8041174252fca6c806f003a0de437a80071b1a0fac33d80951b11001e5d08d8b0b9259a46c694b91086009c38d89bf132a528c5a6800724b5017645a805d056a007419f8447008200a4a5f8ba128c659a402f800f192e1f3437a965f0b92030424b405d916a0172030c6ab00b7139c02d405d803a01041128029004e52fc5d086f12972518c03788510f9a017403094a3169a496c0f281830431018637a87b51a9a353c06082971a961aac2ee82a680bb518c3e682b5067e111c59e890f124e039a00bd4d5055a072400b4041805222d4664805d116a00a400e80271886010402f405d916a00a4664846f0dea22d4014801d004e111c19f82b500c203b468085c90dba)))) (q (q (ReplayFast.packedGroup 6 0x2600195e9001e00c40138007002200243f9842304d2005433e95ef199d0056af78c3a802319dc041400980be0024625400f80da000e00a8003007a00c402d8443006a255c50586ff10d6009c021807d001e1bb4211866d002221742fc8b33219d0046008824b0095010e02d8027000e19dc0d28c40800700f401880271792000c62186770085000e01380070006011433782af1a062854ae0899b03e2340201ec0150079010e0218d04807b004423c80310cda009c01e8045084601f400794db0dda21f4021804b0bf23b9442e95552d722ccc02b931d26aa067436781810779012e013800700a219f434084d3197a342c025895680a3009c0038ba7187630e46248ad70db619ec4ab82d3188a170c0b64043801e310c33e868100a2340a01ec031004e19dc337867500b631240998c44806300540184035804e016418b4031806257a402d80312d46009c02f80f100e2310a018c043004e001c37a8035007a011421180310902110c03e80591d6e1fe4049405987fa08ca018c043004e00c4b5385128063009c0218035007a01140d086f508461bb400880070e3a26f4911805900ba019c68b8cf9263632f4018812300c5019e37a80070e3a270448389bd2446009c01a801102f608145e3931b04aa57145df405d800e009c092908080b31bd4003871d137e24dc0138c41188630ec22788a7108600fa01ec03d000e069423286f5004e004467c86db00ce0164620403d8dda009c0038087137a26fc505805d132a0abc7218c41089e33e436d803c810f009c00385252d4e340a01ac6f50086009c0038035008a108c0438481088601c403e86db2cde536c6248ccf061e0ff41a58e891d6e03cc3fc8f20810f009c04394090a25021e01a808728121bd4003871d1382241c0228027188604941024087804e50245e44035808600d43c68027000e000c00880710db631241c8824b061d01c62218027000e036c1fe82a8806b01c4a048034807b00f4aed4035804e004400385131886092c01a407180860176003878d0005010e013965d000e010c221805c8087009cb2e80070dea1c744de8a0b00e2390c0088043109e33ca021c027000e004403b80030086113c1154077842e0042038c05f004e01141db406d889e004423a800700060d3c24c4063901a04d2013c0a1010e009c093801c80ab213c008404181220152013c02700c601c402d80110116016c031807700b601040368bab0022018c003939f176209742058471089a052c36d866f078e00b413b94b922fa50ac44682a28117092c5d4406d80b6018c0368077abd22ee2036c06300220d3c15d847500b6001c29289bd2bee3cbc5d4406380b6018c0688ba1001d018e02d8bb300c652fc5dc4063800e010422186db0cde01761fd80da80b700440038059842e000a02acb470de20aec22b822508f2039494395cd0472027c13b8121033d0116003800302be108a01cc07700a5004600380c50072004402f805900a500e601c8059008a025201cc059000e01540019421000e000c02c8045043601640228011007202c466c40598142004402d804500b252fc63c40598022066c022801100c6016c5d680ad002200e40228c730886119436d86f5000e19bc95391a12c5901560228c3c80a3016467f4045808a02bc022805f08de1bd40088039000e014402e80e100aa1fe45518a15142e266c4b08a6709a6340a02ec051008a017c029801080a30284022c0452bd2017404581270022011402880391892025c0368c4a812f1b6c0938379000e18f433796a1089e5a9c1638c47048e57b40ec8c3b01da2af2045c04500a200444e3805d174d01c6068806dad4e002202ec0111182011604580450022049c0288052808b1bd42378007002200e4045805d00e2255c50588af10d6257c4cd81f1068a110c022805101e2043c953829300d9017602880451885014e384822701c6014cad78096808b022c0288045000e000c0718010808b001c0018011007201140ae80b0808b001c00188690022049c0038003084611bc37a8513008a26f450588af1c8621ac679847b29ae071c2068f53023e0f9c141874b0a26340468187ef0bee19bc8cf884300b9022e028808b000e03140288ba68117004401c800702be59bc001808b01631fbcb01919f10a203fc0a887b5104620942e185088117001c0af8bc880a300440cd8ba1002200e4028805b234252fc093800900fa11bc37a80f700da325c02280b118cd01b607b800708860d14036808a80a300440cd801100c60144056c2f317420022031c00700c5014623786f5002200e400380c500b62e848d08bb303ee110ca5f8007177203dc028408b800e11840fa4011802a0042033c4430115005600380c48023019c0088007002a000c628805f0fda518c658401580ce00448d08cb0802300540088067015a02bc61c40ad80ce004400a8c3900be175c0274015800e000c3c68007000621a40338011000e000c2378423177e02b43ed80070006106c00a8cb2815b001c0f885251ab900564e48961196e0d14af0401180ce02b40438ba12342001c02f8c5b002200540f880b1867e0ad40608447016226fa056c067010e2ea4050cba100bd025600396a310d2000c04a409380a63c82033c093000e028400180672d46017c076900b03b2311a050c86900cd024ea5f80668117) (q (ReplayFast.packedGroup 6 0x3b406082d905aa1f342108425019a25644ae893711e60e147278b8100aa032c8b280428197183430586ab202a397c81840bd824e00ac02b40ad824e00ac02b83fb0062049c01580448067028c1fd8032811f0104039c0c1009500e603994a3007101ce00b8073011e574c01c80ad024e2d32047c0390d1a1c1c0cc818901961bac04787e4807302f401c804a8187030401e40bd80e6011405ac0b500ae113c05e835d060502f6a6d80ad007a03042238569024e03b423b8017001601cc050836707e611ac05e8025006e029c3a0812322da2024a76833303520154138932f0566171c1df882512861f344c288bf0d7e1ad42c240bd8602113c17695ed04e6097480640b5802e01cc240824b29b600dc050841705da3c02056c01f0082005c055c01f003901ce00f8031204e0102024c0c3015a0d0405d4017a9aa02ac0e48699043a051408c811f00e6005cb13821f009204dc098949481573cac0e480ab0d32136c34980171d0204b427e8e8b0cce53542d583d1081a00dc050805504e6437486d850f21b1026e15f94e3013502aea69842b0d325354442888910ea3cacb1381c91ca602ac29f9634815712fc2d585b3104620ac0558362815f1fbcb01919f10a2054407f82d080f3117c14f40478ce6011a016c69d0dc24fc439886cb0bd600b202cc0a528e602247bc404787fa05ec27b403da6120162012c357004900d6125805c804b007c01b8025001200d41748415004b00dc0cd80b101760d7405a803d089a02bc04480310146516c12e83ff1fea42fc7b3941b014a011c54789d700f213e485090bb004a430a01ec0bd0182496401e40d5882a0074378844d003e502ca1840d380ee02fc06980bb08ea496c05e94a302ee1bc4a4792670f9a4fdc19c947500c1034e92d80bd294605dc37880bf00ee0d9c1f880d3206e0182069c447056a0cec12e8ef305a9011e024804709bd000e00195be8017000c00540c9800605c2063c0032b11031600192b08187000ca8440bf8006306a05dc003180902d60018d708163000c69c40af800631f2056c003184902a60018db68143000c67e409f8006376204bc0031c0d02560018c348127000c68d409180063302045c0031ac1021e0018d48810b000c6a0408380062f8a03fc0031afd01ee0018dee80ef000c6084071800637ca036c0031be9019e0018de280cb000c62640638006328a030c00317e9017e0018d8680bb000c696405b8006366a02cc00319a5015e0018d0680ab000c687405180062b3a025c0031a2901160018cf08087000c68c404180062f4a01fc003177900f60018dcc806f000c67140358006373a019c0031b8100c60018364803f000c00f402d90ba4ea48b2402b80120bcca51869905d201bc10484be804f000c6c8825d1bc50046008802380063b7a010c003030900560018d9106923092008c003184a2fd419e8c04801f0024179815300120bcc0078371168e3a0406f84a10055003e00482f302a60024179807f001e1a6403d925a801f002417983710d32115c15e80df28fa532c26d848d09e606340c180ba801352d4a168005800600140048c11004637641b78de3234200846bf8d412b1256b4ad34009801255f400240098006003c0028027002200840168ba12972518c42187cd001234b46a48d612c7a061c06095f9007d00260018465002a361c0048e06805b000c5f18c1b037621c4a5c88f51086250ca51893705f9009e0028023881a11e43788225297e52e4a31806f10b621443ee880704f21ed443d8029022e067c1f387af0ca24dda007c003184a003c6ff80111b22518c5d087cd1c320304a51817700450056001958902dd004610b8004801f0014206800f005a52e4a31806f10b61f7413c87b510f6045c1f3820f22bd003e3788040800b50b4002800f296a028a007c0050022003c4609027000630446ec8d4101f255b448989312842041c6bf400f801e004400294b5000630446ec8d411bc6119c0dd86fb01f2090448a8003182203e411183b5234235fa008d4092a5a0014008818f046100460018d411822378c757890f124e0d145d091a128c637bc0198d7e800b0014007c6f12946516492d94e1006e52e2006c00300210016a098003000a00340078ef51742518c8d08dcd0f9a35c4004c0c106960a22002c003001a003c2408379180a496ca519463000a0022006d4130006003c0068015174252fca3191a11ac235943e68d2d018252bc030892d1e4a356a00ac4611d5e488c4ab80cc801b000c007837917c6088c8d0802d17ea003460d81bb10e20fbc0eb400d80062fd4240840d06c60032007c015001d008e1a49474802b1134204925b2d4e059cab9827f24b65a9c0b3957306f253841338e39082a4c1c05f80650839004612e8d86801f2e84a2c9309001d0026a3187dd29721df422d82250d5201bc42887b5022e0022007c003294605dc92d80bd0de21be45b88d531c3230946e08e1d044611c407c85f70dbe52e4a318b4d2322210c3e680a91b22111c19f82b527960b6c1b58369124a24a4911892f1302265c120837f0ab2185c0dc87fd01f900269ea9666800f111c17f4003800e000c3ed815a8007001c06280550dea000c0138ce708ca000c013805b187e017c5e280070fda01dc662802312be266c53381ed19da0ecc6744003800e000c00496a70109) (ReplayFast.packedGroup 6 0x163c1b1801706420c7406e88a5085a4bc4107800c80270014a319165005a4c2400392ed0342000c0098247233e1e34448800b801641cc20083ff00cd004e9848005005620b400f80112d4e037400b83628023001c976916528c6000c0d0801f008203b40094005a612001c00f87ed0fde204caf58005297e010407680230035001600e9309000e204caf587e70fba02743f787ed25da007c582840d00fa225c0028851002e01040768023130e004481190190532407200ed309000e204caf587ef0fda4bb400f801d004900b69848007005a1f9c3ee809d07762252016d309000e08bc9769463005a00e4001402d8056518c0169309000e08bc976801f006e00e6206889f275a216c07f4037808206840528031011a3d747ad851b1ebd00c6052804103be018a016d309000e08bc976801f005600b42a983ab0a965964a3180410062130cb01853701da008c2068403006b000c7f24031a612007c015802d000e08bc2a5855300620132001c06500060112016d309003e00ac0168031ad4e013a016d309003e1e940378041000e08bc976802d10b6580c44a889f01da008c1ea840d001606847f9900103de3f92016c02d077600ac4169309000e007c8cf88952d5e02744018362805b4c2400387dd02ae0274074402b8056216c1dd402b9022518c40c96af233e037482f801f0082008c076880900223fe2012c0ed0082008c00581a11fca017c00180608037010400a8ff8802f216c16f401380463f92007c0550dc61144674802d00262f2c0078cb90e0609140cb872d19fe31140d083fd0316224482f944500b1003e02a86e3005a50640074013a82a0152007cc4500aa1b8c9fc8d0d08a233a4685800f008e33fa007c05508a2068462286e327f2502405b806a801b03b47b98040800f001c006800b17420192006c01300360034a108013024e006c018800d001e009400b821700910096022844300ad005e009801b0062049c006800f008a004c00d800d0062049c0078025018e0d4c01b80570142049c03c809b12ae488c76588710122005c03e40258026006c057800d8062049c00680250056005401080ed004600f490c8a0d27ca58847a54025801a009401e800d004a049c1a4805e804b0354053400d806a0034018803d0076012a010c07b007601fa006c031006a008c09380ed089e0d5c01295ed1fea00840068ff6804306b4a458069004100d6093802a801b09cc006809e8037004c093802b0f1a004cb538031024e00543f687f301ba09a400d80c7006e0d8c0508273025e43c444791888047049c02d4013803e001c01f801f00560102003c01f000e00e402040078072008c009805d000e00c401a804500ae007c01e809100a60ff40f4803101da01cc20b8ffa806b015c018804503d200c41fe803506a6105c781803704e6028201ac1e910d20684036402380ba001c038802300ae0d1410b80368047008c02b834b006901c600f91a100290186033834b00fd004e02e8013234207a4018886900c101b60019070802707a402e80070062004c3df806d10ba1a84067406d80ba07a401c806c802707a401c801300e203cc00f91652d46207c07680a51ee501c60f4806d806201860d0806101960112030c1e9018900e600f81e90039004e00f81e9002600740484013803e07a401c8013006200f4030805f01325a8c35681a121de41c4080817e80c30d2c02b4013803e00540f480c508b600c420b80891f3e004ca154015869a005202fc0ed1ff2016e061808f00b5004e22d94651742004c126405d800e007c02e80310106066c020405d800e01740b3875101210176003805d00be021c0cd80a080bb01740cd803c80bf001c03880612d4e007c036805e80e302140cd804480db023c060819b0115017e00380612d4e007c02f819b08ee03b403682b500e901b60cd844707e60d9c0f4806d0f9a5abca4788430dd206840018e55071201c449a406d88ee111c03682f500eb0094933406dad4e066c0258925128201b2038c46b129501b60cd80b509c2024a02fc0612d4e213c02f4061803e034c020405f80ba02440428087011602c415a833f0182111ca3194b929460d9c1f987cd108605dca2e4007815a007c37e96a70446213c04a80072556243c20d805f00c202ec03a807680bf07a420d86fd25562444465891311e657a4b53805f00f6028c038807f02920cfc060806d0286040c064405f80be07a400e803680bf1bf49558911128a06bc0a04007817e025c054809f1d96243c49380a12342518c02f87cd000d025637e92af0062025405f92ab1222232c0a480b901a102b600f80ad03d2007405e8031008102f60f4801d017a046c02281e903420fcc065c003082e41ca05ec46900fa358c488894509c20112056c1e9003a0282035c1e102fe06ac83540518dc6007a01dc1270056011406c80cd024e00ac05680bd04ba0d2c2238929125a249c01d8923127225f44aa88cf12b2010c02880d70709014642288470dbe097402885690592049c07680c102fa05e4306860b0196015404685c71e7a148c1588581027a1f3c3cc806b0ab60c7a06cc0ad017a033412e84471252249c49c8959070e035e20f8e3e8077249c4ac8127005602b405e825d088e15a416480ed01821a9401d9011081a01e405040cd824e00ac05680bd04ba0d2c22385690592))) (q (ReplayFast.packedGroup 4 0x4400b800f10b600bc00280131046518c006916525da10b4215844f003a178407680410046006a00ec02906c5003e00280131046170ca3180ed001a0ce48b292ed0752417c45196af0082008c36186c70db2006c206953b001d006e0d08034801f01040118441160a103444b889f07c219b42e080f3027e23c4479895d001e015c02280430096119424284b32a9a0e0409d4011800a004c411800d00220ea4451842f0875004600282c50026006c36186c70dc61f2c21c8435058600740128883002222441f183e5160a02044ff81c71cf50096009801b0dc600748b2874d099e518c020802301da2dec0074021801e024c048808d0df22d4200ec00500263a3a00dc005016622a2009c017001a1eec3da802f2812004a00bc85103961b14451401390160d8a006d46322ca4bb400295eb104a02bc9f28013002a007c00640158f6a1eec00280dd20b22144217835a8027001441287b50f761b8c82f88a910a22234217802f0f961b34396400d81da010400a800c800b4c2400f800725da00143da880f102e01bc8b295eb002e02bc0094017800a4c2400380dd20b2223c00b8019911a2204216842b0031004e020801527ca03b4006c023004a0084807840d004e0fec80e4005a612001ca049309000e004c206800528c600ac416802d003e) (q (ReplayFast.packedGroup 3 0x148b294630022003ca1e960323221b1c753809d001610340d080032102000483d400b8022003c8c8943d048e518c361878d22ca4bb40069233001500360028011001e580c00b91910d8e3a9c01787b510461e3404e889d287a091ca318041001a085c19c916525da002c58286ab287a170c14880210065002e0d0800300150046006800506b2007c02885f320be22a4411888f0031003e00b800d28c645949768005001e5a9c3f99059002a10b4215842f104615842f585e7005e010400e89a90342000c018808d1ea1003ea31801311521b8c02080230022003c42d800501da027400dd0072016000645680008027) (ReplayFast.packedGroup 1 0x24c240034001a612502400f800100de1ed40558009160a01f2000c01f00021fb43f787e70fba027400280ed0082008c00d4001a5da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36010 : (runProg 6 (evenMask 217) (s36010,get4 s36010 0) p36010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h63 h80 h103 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have good : Claims4 f s36010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 (R u103 Z2816 103) 120),(R (R Z6939 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z3857,Z7770,(R Z588 u16 16)⟩,⟨(R u20 Z1430 20),Z4819,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2122 109),Z5666,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z3080 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z128 65)⟩,⟨(R Z984 u84 84),Z4094,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1606,Z4980,Z1606,Z1606⟩,⟨Z2260,Z6146,Z2260,Z2260⟩⟩,⟨⟨(R Z323 u39 39),Z3430,(R (R Z7440 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1148,Z4314,Z1148,Z1148⟩,⟨Z1822,(R Z5139 u14 14),Z1822,Z1822⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6470,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z483,Z3663,Z7553,Z483⟩,⟨Z1323,Z4567,Z1323,Z1323⟩,⟨Z1946,Z5443,Z1946,Z1946⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z2885 120),Z6975,(R u65 Z26 65)⟩,⟨(R Z617 u80 80),(R Z3978 u14 14),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),Z4852,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2171,Z5754,Z2171,Z2171⟩⟩,⟨⟨(R Z190 u84 84),(R u126 Z3204 126),(R (R Z7293 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z1002 20),(R Z4136 u14 14),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5015,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2282 124),Z6242,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3506,(R (R Z7463 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1184,Z4351,Z1184,Z1184⟩,⟨Z1839,Z5210,Z1839,Z1839⟩,⟨(R Z2460 u16 16),Z6562,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z508,Z3718,(R Z7596 u128 128),Z508⟩,⟨Z1349,Z4656,Z1349,Z1349⟩,⟨Z1976,Z5509,Z1976,Z1976⟩,⟨(R u113 Z2605 113),Z6819,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2942 u125 125),(R Z7026 u128 128),(R u1 Z43 1)⟩,⟨Z750,Z4015,Z750,Z750⟩,⟨Z1500,(R Z4909 u14 14),Z1500,Z1500⟩,⟨Z2198,Z5982,Z2198,Z2198⟩⟩,⟨⟨Z263,Z3324,(R (R Z7401 u16 16) u80 80),Z263⟩,⟨(R u93 Z1082 93),(R Z4156 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,(R Z5068 u14 14),Z1749,Z1749⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6314 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z378 u16 16),Z3572,Z7489,(R Z378 u16 16)⟩,⟨(R u20 Z1206 20),Z4435,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1860,Z5242,Z1860,Z1860⟩,⟨(R u49 Z2498 49),(R Z6650 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z541,Z3760,(R Z7659 u128 128),Z541⟩,⟨Z1382,(R Z4753 u14 14),Z1382,Z1382⟩,⟨(R u103 Z2029 103),Z5537,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2682 49),(R Z6847 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z2986 124),Z7099,(R u1 Z90 1)⟩,⟨Z900,Z4062,Z900,Z900⟩,⟨(R u29 Z1555 29),Z4932,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2236,Z6061,Z2236,Z2236⟩⟩,⟨⟨Z291,Z3373,(R (R Z7419 u16 16) u80 80),Z291⟩,⟨Z1125,Z4204,Z1125,Z1125⟩,⟨Z1789,(R Z5109 u14 14),Z1789,Z1789⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z405 u80 80),Z3619,Z7517,(R Z405 u80 80)⟩,⟨(R u120 Z1247 120),Z4518,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z1905 109),Z5280,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2518 113),Z6761,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z561,Z3816,(R Z7717 u128 128),Z561⟩,⟨Z1407,Z4778,Z1407,Z1407⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5602,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2764 120),(R Z6882 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u120 (R u103 Z2823 103) 120),(R (R Z6944 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z594,Z3875,(R Z7781 u128 128),Z594⟩,⟨Z1445,Z4827,Z1445,Z1445⟩,⟨Z2151,Z5687,Z2151,Z2151⟩⟩,⟨⟨(R u20 Z158 20),(R u124 Z3087 124),Z7208,(R u20 Z158 20)⟩,⟨(R u20 Z990 20),Z4099,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1629 u16 16),Z4985,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2268 u60 60),Z6178,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3437,(R (R Z7445 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1161,Z4326,Z1161,Z1161⟩,⟨Z1826,(R Z5148 u14 14),Z1826,Z1826⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6490 u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z492,Z3675,Z7567,Z492⟩,⟨Z1330,Z4595,Z1330,Z1330⟩,⟨Z1950,Z5454,Z1950,Z1950⟩,⟨Z2575,Z6799,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u120 Z2890 120) u128 128),Z6988,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3990,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4861,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2178,Z5774,Z2178,Z2178⟩⟩,⟨⟨Z194,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7303 u16 16) u80 80),Z194⟩,⟨(R u20 Z1006 20),(R Z4142 u14 14),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5024,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2287 124),Z6270,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z354,Z3530,(R (R Z7472 u16 16) u80 80),Z354⟩,⟨Z1192,Z4380,Z1192,Z1192⟩,⟨Z1847,Z5215,Z1847,Z1847⟩,⟨(R Z2482 u128 128),Z6574,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z512,Z3726,(R Z7611 u128 128),Z512⟩,⟨Z1355,Z4734,Z1355,Z1355⟩,⟨(R u103 Z2009 103),Z5514,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2615 113),Z6823,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2968 u60 60) u62 62),(R (R Z7070 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4024,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),(R Z4914 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2211,Z6002,Z2211,Z2211⟩⟩,⟨⟨Z275,Z3328,(R (R Z7405 u16 16) u80 80),Z275⟩,⟨Z1095,(R Z4165 u14 14),Z1095,Z1095⟩,⟨Z1755,(R Z5091 u14 14),Z1755,Z1755⟩,⟨(R u109 Z2317 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z383,Z3579,Z7495,Z383⟩,⟨(R u20 Z1213 20),Z4447,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1864,Z5253,Z1864,Z1864⟩,⟨(R u49 Z2505 49),Z6717,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z545,Z3764,Z7668,Z545⟩,⟨Z1386,(R Z4757 u14 14),Z1386,Z1386⟩,⟨Z2045,Z5552,Z2045,Z2045⟩,⟨(R u113 Z2714 113),(R Z6855 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z2991 126),(R Z7157 u128 128),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),Z4067,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),Z4957,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2240,Z6070,Z2240,Z2240⟩⟩,⟨⟨Z295,Z3384,(R (R Z7424 u16 16) u80 80),Z295⟩,⟨Z1133,Z4212,Z1133,Z1133⟩,⟨(R u103 Z1798 103),(R Z5117 u14 14),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6406,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z421 1),Z3635,Z7522,(R u1 Z421 1)⟩,⟨(R u29 Z1260 29),Z4527,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1924,Z5418,Z1924,Z1924⟩,⟨(R u49 Z2525 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z565,Z3821,Z7734,Z565⟩,⟨Z1411,Z4801,Z1411,Z1411⟩,⟨Z2069,Z5612,Z2069,Z2069⟩,⟨(R u120 Z2772 120),Z6907,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2869 120),Z6948,(R u1 Z18 1)⟩,⟨Z601,Z3883,Z7797,Z601⟩,⟨(R u124 Z1452 124),Z4833,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2158,Z5711,Z2158,Z2158⟩⟩,⟨⟨Z163,(R u124 Z3094 124),(R Z7214 u128 128),Z163⟩,⟨(R u20 Z994 20),(R Z4122 u14 14),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1637,Z4995,Z1637,Z1637⟩,⟨(R u124 Z2274 124),Z6201,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z334,Z3463,(R (R Z7451 u16 16) u80 80),Z334⟩,⟨Z1170,Z4332,Z1170,Z1170⟩,⟨Z1830,(R Z5158 u14 14),Z1830,Z1830⟩,⟨Z2446,Z6537,Z2446,Z2446⟩⟩,⟨⟨Z498,Z3691,(R Z7577 u128 128),Z498⟩,⟨Z1337,Z4602,Z1337,Z1337⟩,⟨Z1967,Z5459,Z1967,Z1967⟩,⟨(R u49 Z2579 49),Z6807,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨Z35,(R u49 Z2895 49),Z6994,Z35⟩,⟨(R Z718 u80 80),Z3998,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z4870,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2183,Z5838,Z2183,Z2183⟩⟩,⟨⟨(R u65 Z221 65),(R u63 (R Z3235 u61 61) 63),Z7314,(R u65 Z221 65)⟩,⟨(R u20 Z1010 20),(R Z4146 u14 14),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1712,(R Z5059 u14 14),Z1712,Z1712⟩,⟨(R u45 Z2298 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z360,Z3540,(R (R (R Z7478 u16 16) u80 80) u128 128),Z360⟩,⟨Z1197,Z4395,Z1197,Z1197⟩,⟨Z1852,Z5224,Z1852,Z1852⟩,⟨(R (R Z2486 u80 80) u128 128),Z6606,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z519,Z3735,(R Z7622 u128 128),Z519⟩,⟨Z1359,Z4739,Z1359,Z1359⟩,⟨(R u103 Z2021 103),Z5522,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2628,Z6831,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 (R u124 Z2973 124) 126),(R (R Z7080 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4030,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z4923,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2219,Z6022,Z2219,Z2219⟩⟩,⟨⟨Z282,Z3339,(R (R Z7409 u16 16) u80 80),Z282⟩,⟨Z1111,(R Z4170 u14 14),Z1111,Z1111⟩,⟨Z1760,(R Z5096 u14 14),Z1760,Z1760⟩,⟨(R u109 Z2322 109),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z391,Z3594,Z7502,Z391⟩,⟨Z1230,Z4476,Z1230,Z1230⟩,⟨Z1868,Z5262,Z1868,Z1868⟩,⟨(R u113 Z2509 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z550,Z3793,Z7688,Z550⟩,⟨Z1394,(R Z4762 u14 14),Z1394,Z1394⟩,⟨(R (R Z2053 u39 39) u56 56),Z5587,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2753,Z6863,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3018 63),(R (R Z7190 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z936,Z4077,Z936,Z936⟩,⟨(R u63 (R u29 Z1569 29) 63),Z4966,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2244,Z6090,Z2244,Z2244⟩⟩,⟨⟨Z299,Z3393,(R (R Z7428 u16 16) u80 80),Z299⟩,⟨Z1139,Z4219,Z1139,Z1139⟩,⟨(R u103 Z1808 103),(R Z5122 u14 14),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6426,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3642,Z7529,(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z4533,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1930,Z5426,Z1930,Z1930⟩,⟨(R u49 Z2530 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z573,Z3843,Z7742,Z573⟩,⟨(R u20 Z1415 20),Z4806,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u120 Z2075 120),Z5632,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2776 120),Z6911,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2876 120),Z6959,(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z3894,(R Z7831 u128 128),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z4843,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2162,Z5720,Z2162,Z2162⟩⟩,⟨⟨Z182,(R (R u124 Z3101 124) u128 128),Z7249,Z182⟩,⟨(R u20 Z998 20),(R Z4131 u14 14),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5005,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 Z2278 124),Z6226,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3495,(R (R Z7455 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1179,Z4344,Z1179,Z1179⟩,⟨Z1834,(R Z5173 u14 14),Z1834,Z1834⟩,⟨Z2456,Z6546,Z2456,Z2456⟩⟩,⟨⟨Z503,Z3712,Z7583,Z503⟩,⟨Z1344,Z4650,Z1344,Z1344⟩,⟨Z1972,Z5475,Z1972,Z1972⟩,⟨(R u49 Z2591 49),Z6811,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2927 113),Z7013,(R u1 Z39 1)⟩,⟨Z722,Z4007,Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z4904 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2187,Z5966,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z233 65),Z3319,(R Z7382 u128 128),(R u65 Z233 65)⟩,⟨(R u29 Z1051 29),(R Z4151 u14 14),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1733,(R Z5063 u14 14),Z1733,Z1733⟩,⟨(R u45 Z2303 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z369,Z3566,(R (R (R Z7485 u16 16) u80 80) u128 128),Z369⟩,⟨Z1201,Z4426,Z1201,Z1201⟩,⟨Z1856,Z5230,Z1856,Z1856⟩,⟨(R u49 Z2492 49),(R Z6626 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z530,Z3741,Z7640,Z530⟩,⟨Z1370,Z4744,Z1370,Z1370⟩,⟨(R u103 Z2025 103),Z5532,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2662 124),Z6839,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2979 126),Z7084,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4050 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4927,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2229,(R (R Z6042 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z287,Z3355,(R (R Z7413 u16 16) u80 80),Z287⟩,⟨Z1118,Z4198,Z1118,Z1118⟩,⟨Z1765,(R Z5104 u14 14),Z1765,Z1765⟩,⟨Z2329,Z6358,Z2329,Z2329⟩⟩,⟨⟨(R Z400 u80 80),Z3615,(R Z7511 u128 128),(R Z400 u80 80)⟩,⟨(R u120 Z1237 120),Z4495,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u45 Z1879 45),Z5271,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2513 113),Z6755,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z556,Z3799,Z7699,Z556⟩,⟨Z1401,Z4773,Z1401,Z1401⟩,⟨(R u103 Z2060 103),Z5593,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6868 u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3033 124),(R (R Z7194 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z980,Z4083,Z980,Z980⟩,⟨(R u93 Z1590 93),Z4972,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2251,Z6114,Z2251,Z2251⟩⟩,⟨⟨Z308,Z3412,(R (R (R Z7433 u16 16) u80 80) u128 128),Z308⟩,⟨Z1144,Z4228,Z1144,Z1144⟩,⟨Z1818,(R Z5131 u14 14),Z1818,Z1818⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6450,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z469,Z3649,(R Z7538 u128 128),Z469⟩,⟨Z1307,Z4556,Z1307,Z1307⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨(R u113 Z2551 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z580,Z3850,Z7749,Z580⟩,⟨(R u20 Z1421 20),Z4814,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2110 109),Z5654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R (R Z6934 u16 16) u80 80),Z2787,Z2787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z2817 120),(R (R Z6940 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z3861,(R Z7775 u128 128),(R Z590 u16 16)⟩,⟨Z1440,Z4820,Z1440,Z1440⟩,⟨Z2133,Z5673,Z2133,Z2133⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z3081 124),Z7202,(R u65 Z129 65)⟩,⟨(R Z985 u84 84),Z4095,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1624,Z4981,Z1624,Z1624⟩,⟨(R Z2263 u60 60),Z6158,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z3432,(R (R Z7442 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1154,Z4318,Z1154,Z1154⟩,⟨Z1823,(R Z5141 u14 14),Z1823,Z1823⟩,⟨(R u109 Z2412 109),Z6478,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z486,Z3671,Z7555,Z486⟩,⟨Z1327,Z4568,Z1327,Z1327⟩,⟨Z1947,Z5445,Z1947,Z1947⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u120 Z2887 120) u128 128),Z6976,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z3979 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z4853,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2175,Z5755,Z2175,Z2175⟩⟩,⟨⟨(R Z191 u84 84),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7296 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z1003 20),(R Z4138 u14 14),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2283,Z6246,Z2283,Z2283⟩⟩,⟨⟨(R u103 Z346 103),Z3510,(R (R Z7466 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1186,Z4370,Z1186,Z1186⟩,⟨Z1840,Z5211,Z1840,Z1840⟩,⟨(R Z2461 u16 16),(R Z6565 u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z509,Z3719,(R Z7604 u128 128),Z509⟩,⟨Z1350,Z4675,Z1350,Z1350⟩,⟨(R u103 Z2004 103),Z5510,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2612 113),Z6820,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2946,(R Z7052 u128 128),(R u1 Z44 1)⟩,⟨Z767,Z4016,Z767,Z767⟩,⟨(R u29 Z1501 29),(R Z4910 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2199,Z5986,Z2199,Z2199⟩⟩,⟨⟨Z266,Z3325,(R (R Z7402 u16 16) u80 80),Z266⟩,⟨(R u93 Z1083 93),(R Z4161 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,(R Z5088 u14 14),Z1750,Z1750⟩,⟨(R u109 Z2313 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3574,Z7490,(R Z379 u16 16)⟩,⟨(R u20 Z1207 20),Z4442,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1861,Z5247,Z1861,Z1861⟩,⟨(R u49 Z2499 49),Z6666,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z542,Z3761,Z7660,Z542⟩,⟨Z1383,(R Z4754 u14 14),Z1383,Z1383⟩,⟨Z2030,Z5542,Z2030,Z2030⟩,⟨(R u49 Z2693 49),Z6848,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z2988 124),(R Z7106 u128 128),(R u1 Z91 1)⟩,⟨Z901,Z4063,Z901,Z901⟩,⟨(R u29 Z1556 29),Z4952,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2237,Z6062,Z2237,Z2237⟩⟩,⟨⟨Z292,Z3375,(R (R Z7421 u16 16) u80 80),Z292⟩,⟨Z1128,Z4206,Z1128,Z1128⟩,⟨(R Z1791 u39 39),(R Z5110 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6394,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z406,Z3620,Z7518,Z406⟩,⟨(R Z1248 u84 84),Z4519,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5292,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2521 113),(R Z6763 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z562,Z3817,Z7718,Z562⟩,⟨Z1408,Z4779,Z1408,Z1408⟩,⟨(R u103 Z2065 103),Z5603,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 Z2768 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u103 Z2829 103),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u1 Z11 1)⟩,⟨Z595,Z3880,(R Z7790 u128 128),Z595⟩,⟨(R u124 Z1446 124),Z4828,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2152,Z5693,Z2152,Z2152⟩⟩,⟨⟨Z159,(R u124 Z3088 124),Z7210,Z159⟩,⟨(R u20 Z991 20),Z4102,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1630 u16 16),Z4986,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2270,Z6182,Z2270,Z2270⟩⟩,⟨⟨Z331,Z3439,(R (R Z7446 u16 16) u80 80),Z331⟩,⟨Z1164,Z4327,Z1164,Z1164⟩,⟨Z1827,(R Z5150 u14 14),Z1827,Z1827⟩,⟨Z2435,Z6510,Z2435,Z2435⟩⟩,⟨⟨Z495,Z3677,Z7570,Z495⟩,⟨Z1333,Z4596,Z1333,Z1333⟩,⟨Z1962,Z5455,Z1962,Z1962⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2891 120) u128 128),(R Z6991 u128 128),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3991,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z4862,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2179,Z5796,Z2179,Z2179⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7305 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1007 20),(R Z4143 u14 14),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5036,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2288 124),Z6282,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z356,Z3531,(R (R (R Z7473 u16 16) u80 80) u128 128),Z356⟩,⟨Z1193,Z4384,Z1193,Z1193⟩,⟨Z1848,Z5216,Z1848,Z1848⟩,⟨(R Z2483 u80 80),Z6578,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z513,Z3729,Z7612,Z513⟩,⟨Z1356,Z4736,Z1356,Z1356⟩,⟨(R u103 Z2010 103),Z5515,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2616 113),(R Z6828 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2969 u60 60) u62 62),(R (R Z7071 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z4025,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),(R Z4915 u14 14),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2212,Z6006,Z2212,Z2212⟩⟩,⟨⟨Z276,Z3333,(R (R Z7406 u16 16) u80 80),Z276⟩,⟨Z1096,(R Z4167 u14 14),Z1096,Z1096⟩,⟨Z1756,(R Z5092 u14 14),Z1756,Z1756⟩,⟨(R u109 Z2318 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z385,Z3589,Z7496,Z385⟩,⟨Z1215,Z4451,Z1215,Z1215⟩,⟨Z1865,Z5258,Z1865,Z1865⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z546,Z3767,(R Z7672 u128 128),Z546⟩,⟨Z1388,(R Z4758 u14 14),Z1388,Z1388⟩,⟨Z2048,Z5553,Z2048,Z2048⟩,⟨(R Z2731 u125 125),Z6856,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2999,(R (R Z7173 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),Z4070,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z4959,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2241,Z6073,Z2241,Z2241⟩⟩,⟨⟨Z296,Z3385,(R (R Z7425 u16 16) u80 80),Z296⟩,⟨Z1134,Z4213,Z1134,Z1134⟩,⟨Z1799,(R Z5118 u14 14),Z1799,Z1799⟩,⟨(R u109 Z2362 109),Z6410,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3637,Z7524,(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),Z4528,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1925,Z5420,Z1925,Z1925⟩,⟨(R u49 Z2526 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z567,Z3823,Z7735,Z567⟩,⟨Z1412,Z4802,Z1412,Z1412⟩,⟨(R u120 Z2070 120),Z5618,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2773 120),Z6908,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2870 120),Z6949,(R u65 Z19 65)⟩,⟨Z605,Z3884,(R Z7802 u128 128),Z605⟩,⟨(R u124 Z1455 124),Z4838,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2159,Z5712,Z2159,Z2159⟩⟩,⟨⟨Z172,(R u124 Z3098 124),(R Z7226 u128 128),Z172⟩,⟨(R u20 Z995 20),(R Z4123 u14 14),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),Z4997,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2275,Z6206,Z2275,Z2275⟩⟩,⟨⟨(R u103 Z335 103),Z3464,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u103 Z335 103)⟩,⟨Z1172,Z4334,Z1172,Z1172⟩,⟨Z1831,(R Z5159 u14 14),Z1831,Z1831⟩,⟨Z2447,Z6538,Z2447,Z2447⟩⟩,⟨⟨Z499,Z3707,Z7578,Z499⟩,⟨Z1341,Z4603,Z1341,Z1341⟩,⟨Z1969,Z5464,Z1969,Z1969⟩,⟨(R u49 Z2586 49),Z6808,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 Z2907 49),Z7002,(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z3999,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z4883,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2184,Z5954,Z2184,Z2184⟩⟩,⟨⟨(R u65 Z226 65),(R u63 (R Z3237 u61 61) 63),Z7324,(R u65 Z226 65)⟩,⟨Z1042,(R Z4147 u14 14),Z1042,Z1042⟩,⟨Z1723,(R Z5060 u14 14),Z1723,Z1723⟩,⟨(R u45 Z2299 45),(R (R Z6297 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z363,Z3542,(R (R Z7481 u16 16) u80 80),Z363⟩,⟨Z1198,Z4396,Z1198,Z1198⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨(R (R Z2487 u80 80) u128 128),Z6614,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z522,Z3737,Z7633,Z522⟩,⟨Z1360,Z4740,Z1360,Z1360⟩,⟨(R u103 Z2022 103),Z5523,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6832,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z2975 124),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4031,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z4924,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2220,(R Z6026 u128 128),Z2220,Z2220⟩⟩,⟨⟨Z284,Z3351,(R (R (R Z7410 u16 16) u80 80) u128 128),Z284⟩,⟨Z1114,(R Z4171 u14 14),Z1114,Z1114⟩,⟨Z1761,(R Z5097 u14 14),Z1761,Z1761⟩,⟨(R u109 Z2324 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z392,Z3595,Z7505,Z392⟩,⟨(R u120 Z1231 120),Z4487,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1869,Z5263,Z1869,Z1869⟩,⟨(R u113 Z2510 113),Z6750,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z551,Z3794,Z7690,Z551⟩,⟨Z1395,(R Z4763 u14 14),Z1395,Z1395⟩,⟨(R (R Z2055 u39 39) u56 56),Z5589,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6864,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3023 u60 60),(R (R Z7191 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z941 20),Z4078,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1580 93),Z4968,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2246,Z6094,Z2246,Z2246⟩⟩,⟨⟨Z300,Z3395,(R (R Z7429 u16 16) u80 80),Z300⟩,⟨Z1140,Z4220,Z1140,Z1140⟩,⟨(R u103 Z1809 103),(R Z5127 u14 14),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u45 Z2383 45),Z6434,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R Z7530 u128 128),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z4534,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1931,Z5431,Z1931,Z1931⟩,⟨(R u49 Z2531 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z574,Z3845,Z7744,Z574⟩,⟨Z1416,Z4807,Z1416,Z1416⟩,⟨(R u120 Z2076 120),Z5633,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z2777 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2878 120),(R Z6970 u128 128),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z3950,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),Z4844,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2164,Z5732,Z2164,Z2164⟩⟩,⟨⟨Z185,(R u124 Z3102 124),(R Z7271 u128 128),Z185⟩,⟨(R u20 Z999 20),(R Z4132 u14 14),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5006,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2279,(R (R Z6233 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u103 Z342 103),Z3496,(R (R Z7459 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1180,Z4346,Z1180,Z1180⟩,⟨Z1835,(R Z5178 u14 14),Z1835,Z1835⟩,⟨(R Z2457 u16 16),Z6554,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z504,Z3713,(R Z7587 u128 128),Z504⟩,⟨Z1345,Z4651,Z1345,Z1345⟩,⟨Z1973,Z5476,Z1973,Z1973⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2928 113),(R Z7015 u128 128),(R u1 Z40 1)⟩,⟨Z724,Z4010,Z724,Z724⟩,⟨(R u93 Z1494 93),(R Z4906 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2188,(R (R Z5970 u16 16) u80 80),Z2188,Z2188⟩⟩,⟨⟨Z244,Z3320,(R (R Z7398 u16 16) u80 80),Z244⟩,⟨(R u93 Z1070 93),(R Z4152 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5064 u14 14),Z1735,Z1735⟩,⟨(R u45 Z2306 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z372,Z3568,(R (R Z7486 u16 16) u80 80),Z372⟩,⟨(R u20 Z1202 20),Z4427,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1857,Z5236,Z1857,Z1857⟩,⟨(R u49 Z2493 49),Z6630,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z531,Z3756,Z7644,Z531⟩,⟨Z1376,Z4745,Z1376,Z1376⟩,⟨(R u103 Z2026 103),Z5533,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6840,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩⟩,⟨⟨⟨Z87,(R u126 (R u124 Z2983 124) 126),Z7085,Z87⟩,⟨Z883,(R Z4051 u14 14),Z883,Z883⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4928,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2230,Z6045,Z2230,Z2230⟩⟩,⟨⟨Z288,Z3357,(R (R Z7415 u16 16) u80 80),Z288⟩,⟨Z1119,Z4200,Z1119,Z1119⟩,⟨(R Z1786 u39 39),(R Z5105 u14 14),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3616,Z7512,(R Z401 u80 80)⟩,⟨Z1241,Z4514,Z1241,Z1241⟩,⟨(R u45 Z1880 45),Z5272,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2514 113),Z6756,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z557,Z3811,Z7705,Z557⟩,⟨Z1403,Z4774,Z1403,Z1403⟩,⟨(R u103 Z2061 103),Z5598,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6873 u128 128),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3034 124),(R (R Z7198 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z981,Z4084,Z981,Z981⟩,⟨(R u93 Z1591 93),Z4973,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2253,Z6122,Z2253,Z2253⟩⟩,⟨⟨Z314,Z3415,(R (R Z7434 u16 16) u80 80),Z314⟩,⟨Z1145,Z4231,Z1145,Z1145⟩,⟨Z1819,(R Z5132 u14 14),Z1819,Z1819⟩,⟨(R u45 Z2395 45),Z6454,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z475,Z3651,Z7546,Z475⟩,⟨Z1317,Z4562,Z1317,Z1317⟩,⟨Z1940,Z5436,Z1940,Z1940⟩,⟨(R u113 Z2552 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z581,Z3852,Z7750,Z581⟩,⟨(R u20 Z1424 20),Z4815,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2802 63),(R (R Z6935 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R u103 Z2819 103) 120),(R (R Z6941 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z591 u16 16),Z3866,Z7776,(R Z591 u16 16)⟩,⟨Z1442,Z4821,Z1442,Z1442⟩,⟨Z2136,Z5674,Z2136,Z2136⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3082 124),Z7203,(R u65 Z130 65)⟩,⟨(R Z986 u84 84),Z4096,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),Z4982,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2266 u60 60),Z6170,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z328,Z3433,(R (R (R Z7443 u16 16) u80 80) u128 128),Z328⟩,⟨Z1155,Z4322,Z1155,Z1155⟩,⟨Z1824,(R Z5142 u14 14),Z1824,Z1824⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6482,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z488,Z3672,(R Z7556 u128 128),Z488⟩,⟨Z1328,Z4570,Z1328,Z1328⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R u113 Z2557 113),Z6796,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u120 Z2888 120) u128 128),(R Z6981 u128 128),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z3980 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z4854,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2176,Z5756,Z2176,Z2176⟩⟩,⟨⟨(R Z192 u84 84),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7298 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z1004 20),(R Z4139 u14 14),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5022,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2284 124),Z6254,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z347,Z3527,(R (R (R Z7467 u16 16) u80 80) u128 128),Z347⟩,⟨Z1187,Z4374,Z1187,Z1187⟩,⟨Z1844,Z5212,Z1844,Z1844⟩,⟨Z2466,(R Z6566 u128 128),Z2466,Z2466⟩⟩,⟨⟨Z510,Z3722,Z7605,Z510⟩,⟨Z1352,Z4676,Z1352,Z1352⟩,⟨(R u103 Z2007 103),Z5511,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2613 113),Z6821,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2956,(R (R Z7068 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z4022,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R Z4911 u14 14),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2209,Z5990,Z2209,Z2209⟩⟩,⟨⟨(R Z269 u14 14),Z3326,(R (R Z7403 u16 16) u80 80),(R Z269 u14 14)⟩,⟨(R u93 Z1088 93),(R Z4163 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1752,(R Z5089 u14 14),Z1752,Z1752⟩,⟨(R u109 Z2314 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z380,Z3575,Z7491,Z380⟩,⟨Z1209,Z4443,Z1209,Z1209⟩,⟨Z1862,Z5248,Z1862,Z1862⟩,⟨(R u49 Z2500 49),Z6714,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z543,Z3762,(R Z7666 u128 128),Z543⟩,⟨Z1384,(R Z4755 u14 14),Z1384,Z1384⟩,⟨Z2041,Z5544,Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z2989 126),Z7107,(R u1 Z92 1)⟩,⟨Z908,Z4065,Z908,Z908⟩,⟨(R u63 (R u29 Z1557 29) 63),Z4953,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2238,Z6066,Z2238,Z2238⟩⟩,⟨⟨Z293,Z3378,(R (R (R Z7422 u16 16) u80 80) u128 128),Z293⟩,⟨Z1131,Z4208,Z1131,Z1131⟩,⟨(R u103 Z1796 103),(R Z5115 u14 14),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2359 109),(R Z6398 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3632,Z7520,(R u1 Z408 1)⟩,⟨Z1254,Z4520,Z1254,Z1254⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5293,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2523 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z563,Z3818,(R Z7722 u128 128),Z563⟩,⟨Z1409,Z4799,Z1409,Z1409⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5610,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u126 Z2769 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u103 Z2832 103),Z6946,(R u1 Z12 1)⟩,⟨Z599,Z3881,(R Z7793 u128 128),Z599⟩,⟨(R u124 Z1449 124),Z4829,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2156,Z5708,Z2156,Z2156⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z3092 124),Z7212,(R u20 Z160 20)⟩,⟨(R u20 Z992 20),Z4103,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1631 u16 16),Z4991,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u124 Z2271 124),Z6186,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z332,Z3460,(R (R Z7447 u16 16) u80 80),Z332⟩,⟨Z1167,Z4328,Z1167,Z1167⟩,⟨Z1828,(R Z5151 u14 14),Z1828,Z1828⟩,⟨Z2440,Z6526,Z2440,Z2440⟩⟩,⟨⟨Z496,Z3689,Z7571,Z496⟩,⟨Z1335,Z4599,Z1335,Z1335⟩,⟨Z1963,Z5457,Z1963,Z1963⟩,⟨(R u49 Z2577 49),(R Z6805 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2892 120) u128 128),Z6992,(R u65 Z32 65)⟩,⟨Z714,Z3995,Z714,Z714⟩,⟨(R u93 Z1485 93),Z4863,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2180,Z5797,Z2180,Z2180⟩⟩,⟨⟨(R u1 Z206 1),(R u63 Z3216 63),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u1 Z206 1)⟩,⟨(R u20 Z1008 20),(R Z4144 u14 14),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5042,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2290,Z6286,Z2290,Z2290⟩⟩,⟨⟨Z357,Z3533,(R (R Z7475 u16 16) u80 80),Z357⟩,⟨Z1195,Z4386,Z1195,Z1195⟩,⟨Z1850,Z5217,Z1850,Z1850⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6597 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z516,Z3732,(R Z7617 u128 128),Z516⟩,⟨Z1357,Z4737,Z1357,Z1357⟩,⟨(R u103 Z2013 103),Z5516,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2617 113),Z6829,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2970 u60 60),(R (R Z7074 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z776,Z4027,Z776,Z776⟩,⟨(R u93 Z1529 93),(R Z4916 u14 14),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2214,Z6014,Z2214,Z2214⟩⟩,⟨⟨Z277,Z3335,(R (R Z7407 u16 16) u80 80),Z277⟩,⟨Z1107,(R Z4168 u14 14),Z1107,Z1107⟩,⟨Z1758,(R Z5093 u14 14),Z1758,Z1758⟩,⟨(R u109 Z2319 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z386,Z3591,(R Z7500 u128 128),Z386⟩,⟨(R u20 Z1218 20),Z4452,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R Z6730 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z547,Z3773,(R Z7684 u128 128),Z547⟩,⟨Z1389,(R Z4759 u14 14),Z1389,Z1389⟩,⟨(R (R Z2051 u39 39) u56 56),Z5554,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3011 63),Z7180,(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4071,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),Z4960,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩⟩,⟨⟨Z297,Z3390,(R (R Z7426 u16 16) u80 80),Z297⟩,⟨Z1137,Z4215,Z1137,Z1137⟩,⟨Z1800,(R Z5120 u14 14),Z1800,Z1800⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6414,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3639,Z7525,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z4531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1927,Z5422,Z1927,Z1927⟩,⟨(R u49 Z2527 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z568,Z3825,(R Z7740 u128 128),Z568⟩,⟨Z1413,Z4803,Z1413,Z1413⟩,⟨(R u120 Z2072 120),Z5619,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z2774 120) 126),Z6909,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2872 120),Z6952,(R u65 Z20 65)⟩,⟨Z606,Z3885,Z7818,Z606⟩,⟨(R u124 Z1458 124),Z4840,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2160,Z5718,Z2160,Z2160⟩⟩,⟨⟨Z176,(R (R u124 Z3099 124) u128 128),Z7227,Z176⟩,⟨(R u20 Z996 20),(R Z4124 u14 14),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1654 u128 128),Z5002,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2276 124),Z6210,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3465,(R (R Z7453 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1175,Z4336,Z1175,Z1175⟩,⟨Z1832,(R Z5160 u14 14),Z1832,Z1832⟩,⟨Z2449,Z6541,Z2449,Z2449⟩⟩,⟨⟨Z500,Z3708,Z7580,Z500⟩,⟨Z1342,Z4604,Z1342,Z1342⟩,⟨Z1970,Z5467,Z1970,Z1970⟩,⟨(R u49 Z2587 49),Z6809,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2908 49),(R Z7008 u128 128),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4003,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z4884,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2185,Z5958,Z2185,Z2185⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3274 63),Z7330,(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R Z4148 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,(R Z5061 u14 14),Z1729,Z1729⟩,⟨(R u45 Z2301 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z365,Z3563,(R (R (R Z7482 u16 16) u80 80) u128 128),Z365⟩,⟨Z1199,Z4422,Z1199,Z1199⟩,⟨Z1854,Z5226,Z1854,Z1854⟩,⟨(R u49 Z2490 49),Z6622,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z524,Z3738,Z7636,Z524⟩,⟨Z1362,Z4741,Z1362,Z1362⟩,⟨(R u103 Z2023 103),Z5525,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6833,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2976 124),Z7082,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4032,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4925,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2223,Z6033,Z2223,Z2223⟩⟩,⟨⟨Z285,Z3352,(R (R Z7411 u16 16) u80 80),Z285⟩,⟨Z1116,(R Z4172 u14 14),Z1116,Z1116⟩,⟨Z1762,(R Z5102 u14 14),Z1762,Z1762⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z395,Z3613,Z7506,Z395⟩,⟨Z1235,Z4488,Z1235,Z1235⟩,⟨Z1870,Z5268,Z1870,Z1870⟩,⟨(R u113 Z2511 113),Z6753,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z554,Z3795,Z7691,Z554⟩,⟨Z1396,Z4769,Z1396,Z1396⟩,⟨(R u103 Z2057 103),Z5591,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6865,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3028 124),(R (R Z7192 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z962,Z4079,Z962,Z962⟩,⟨(R u93 Z1581 93),Z4969,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2247,Z6102,Z2247,Z2247⟩⟩,⟨⟨Z302,Z3397,(R (R Z7431 u16 16) u80 80),Z302⟩,⟨Z1142,Z4226,Z1142,Z1142⟩,⟨(R u103 Z1810 103),(R Z5128 u14 14),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6442,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z455,Z3645,Z7532,Z455⟩,⟨(R u93 Z1293 93),Z4535,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u49 Z2532 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z575,Z3847,(R Z7747 u128 128),Z575⟩,⟨(R u20 Z1418 20),Z4808,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u126 Z2778 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2879 120),Z6971,(R u65 Z24 65)⟩,⟨(R Z614 u80 80),Z3974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),Z4849,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2166,Z5733,Z2166,Z2166⟩⟩,⟨⟨(R Z188 u84 84),(R (R u124 Z3103 124) u128 128),(R Z7277 u128 128),(R Z188 u84 84)⟩,⟨(R u20 Z1000 20),(R Z4134 u14 14),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5007,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u124 Z2280 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z343,Z3500,(R (R (R Z7460 u16 16) u80 80) u128 128),Z343⟩,⟨Z1181,Z4347,Z1181,Z1181⟩,⟨Z1836,Z5208,Z1836,Z1836⟩,⟨(R Z2458 u16 16),Z6558,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z506,Z3715,Z7589,Z506⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨Z1974,Z5489,Z1974,Z1974⟩,⟨(R u113 Z2603 113),(R Z6817 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2933 113),Z7016,(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z4011,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4907 u14 14),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩⟩,⟨⟨Z247,Z3321,(R (R Z7399 u16 16) u80 80),Z247⟩,⟨(R u93 Z1076 93),(R Z4154 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R Z5066 u14 14),Z1736,Z1736⟩,⟨(R u45 Z2308 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z376,Z3569,(R (R (R Z7487 u16 16) u80 80) u128 128),Z376⟩,⟨Z1203,Z4428,Z1203,Z1203⟩,⟨Z1858,Z5238,Z1858,Z1858⟩,⟨(R u49 Z2496 49),Z6642,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z536,Z3758,Z7645,Z536⟩,⟨Z1380,Z4746,Z1380,Z1380⟩,⟨(R u103 Z2027 103),Z5535,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2668 124),Z6841,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R u124 Z2984 124) 126),Z7086,Z88⟩,⟨(R u20 Z894 20),(R Z4052 u14 14),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1553,Z4930,Z1553,Z1553⟩,⟨Z2232,Z6046,Z2232,Z2232⟩⟩,⟨⟨Z289,Z3359,(R (R Z7416 u16 16) u80 80),Z289⟩,⟨Z1121,Z4202,Z1121,Z1121⟩,⟨(R Z1787 u39 39),(R Z5106 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3617,Z7515,(R Z403 u80 80)⟩,⟨(R u120 Z1242 120),Z4515,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z1894 u39 39),Z5278,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2515 113),Z6757,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z559,Z3813,Z7706,Z559⟩,⟨Z1404,Z4775,Z1404,Z1404⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5599,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6877 u128 128),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3035 124),(R (R Z7199 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z982,Z4087,Z982,Z982⟩,⟨(R u93 Z1593 93),Z4974,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2255,Z6130,Z2255,Z2255⟩⟩,⟨⟨Z317,Z3417,(R (R Z7435 u16 16) u80 80),Z317⟩,⟨Z1146,Z4232,Z1146,Z1146⟩,⟨Z1820,(R Z5133 u14 14),Z1820,Z1820⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6458,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z479,Z3654,(R Z7551 u128 128),Z479⟩,⟨Z1321,Z4563,Z1321,Z1321⟩,⟨Z1943,Z5437,Z1943,Z1943⟩,⟨(R u113 Z2553 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z585,Z3854,(R Z7753 u128 128),Z585⟩,⟨Z1425,Z4816,Z1425,Z1425⟩,⟨(R u109 Z2116 109),Z5657,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2805 63),(R (R Z6936 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2820 120),(R (R Z6942 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z593,Z3868,Z7777,Z593⟩,⟨(R u124 Z1443 124),Z4826,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2150,Z5675,Z2150,Z2150⟩⟩,⟨⟨Z141,(R u124 Z3086 124),Z7204,Z141⟩,⟨Z988,Z4097,Z988,Z988⟩,⟨Z1628,Z4984,Z1628,Z1628⟩,⟨(R Z2267 u60 60),(R (R Z6174 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z329,Z3434,(R (R Z7444 u16 16) u80 80),Z329⟩,⟨Z1158,Z4325,Z1158,Z1158⟩,⟨Z1825,(R Z5143 u14 14),Z1825,Z1825⟩,⟨(R u109 Z2421 109),Z6486,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z489,Z3674,Z7558,Z489⟩,⟨Z1329,Z4572,Z1329,Z1329⟩,⟨Z1949,Z5449,Z1949,Z1949⟩,⟨(R u113 Z2558 113),Z6797,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z2889 120),Z6986,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3984,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1478 29),Z4859,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2177,Z5768,Z2177,Z2177⟩⟩,⟨⟨(R Z193 u84 84),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7300 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u20 Z1005 20),(R Z4140 u14 14),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5023,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2285 124),Z6266,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z353,Z3528,(R (R Z7468 u16 16) u80 80),Z353⟩,⟨Z1191,Z4378,Z1191,Z1191⟩,⟨Z1846,Z5213,Z1846,Z1846⟩,⟨Z2472,Z6569,Z2472,Z2472⟩⟩,⟨⟨Z511,Z3724,Z7606,Z511⟩,⟨Z1353,(R Z4733 u14 14),Z1353,Z1353⟩,⟨(R u103 Z2008 103),Z5512,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2614 113),Z6822,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2966,(R (R Z7069 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),Z4023,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R Z4912 u14 14),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2210,Z5998,Z2210,Z2210⟩⟩,⟨⟨Z270,Z3327,(R (R Z7404 u16 16) u80 80),Z270⟩,⟨Z1091,(R Z4164 u14 14),Z1091,Z1091⟩,⟨Z1753,(R Z5090 u14 14),Z1753,Z1753⟩,⟨(R u109 Z2315 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z382,Z3578,Z7494,Z382⟩,⟨(R u20 Z1212 20),Z4444,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1863,Z5249,Z1863,Z1863⟩,⟨(R u49 Z2502 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z544,Z3763,Z7667,Z544⟩,⟨Z1385,(R Z4756 u14 14),Z1385,Z1385⟩,⟨Z2043,Z5545,Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 Z2990 126),(R Z7117 u128 128),(R u1 Z99 1)⟩,⟨(R Z930 u84 84),Z4066,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),Z4955,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2239,Z6069,Z2239,Z2239⟩⟩,⟨⟨Z294,Z3382,(R (R Z7423 u16 16) u80 80),Z294⟩,⟨Z1132,Z4211,Z1132,Z1132⟩,⟨(R u103 Z1797 103),(R Z5116 u14 14),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2360 109),Z6402,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3633,(R Z7521 u128 128),(R u1 Z420 1)⟩,⟨(R u29 Z1255 29),Z4526,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1917 109),Z5298,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2524 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z564,Z3820,Z7733,Z564⟩,⟨Z1410,Z4800,Z1410,Z1410⟩,⟨(R u120 Z2068 120),Z5611,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6903,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2867 120),Z6947,(R u1 Z15 1)⟩,⟨Z600,Z3882,(R Z7795 u128 128),Z600⟩,⟨Z1451,Z4832,Z1451,Z1451⟩,⟨Z2157,Z5710,Z2157,Z2157⟩⟩,⟨⟨(R u20 Z161 20),(R u124 Z3093 124),Z7213,(R u20 Z161 20)⟩,⟨(R u20 Z993 20),Z4104,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1632 u16 16),Z4993,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2272,Z6194,Z2272,Z2272⟩⟩,⟨⟨(R u103 Z333 103),Z3462,(R (R Z7450 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1169,Z4330,Z1169,Z1169⟩,⟨Z1829,(R Z5152 u14 14),Z1829,Z1829⟩,⟨Z2441,Z6534,Z2441,Z2441⟩⟩,⟨⟨Z497,Z3690,Z7572,Z497⟩,⟨Z1336,Z4600,Z1336,Z1336⟩,⟨Z1966,Z5458,Z1966,Z1966⟩,⟨(R u49 Z2578 49),Z6806,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2893,Z6993,(R u65 Z34 65)⟩,⟨Z715,Z3996,Z715,Z715⟩,⟨(R u93 Z1486 93),Z4869,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2182,Z5802,Z2182,Z2182⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R Z3234 u61 61) 63),Z7310,(R u1 Z207 1)⟩,⟨(R u20 Z1009 20),(R Z4145 u14 14),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5058 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2297 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z359,Z3536,(R (R Z7477 u16 16) u80 80),Z359⟩,⟨Z1196,Z4388,Z1196,Z1196⟩,⟨Z1851,Z5222,Z1851,Z1851⟩,⟨(R (R Z2485 u80 80) u128 128),Z6602,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z518,Z3733,Z7618,Z518⟩,⟨Z1358,Z4738,Z1358,Z1358⟩,⟨(R u103 Z2016 103),Z5521,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2626,Z6830,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z2972 u60 60) u62 62),(R (R Z7076 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4028,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4922,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2215,Z6018,Z2215,Z2215⟩⟩,⟨⟨Z281,Z3337,(R (R Z7408 u16 16) u80 80),Z281⟩,⟨Z1108,(R Z4169 u14 14),Z1108,Z1108⟩,⟨Z1759,(R Z5095 u14 14),Z1759,Z1759⟩,⟨(R u109 Z2321 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z389,Z3593,Z7501,Z389⟩,⟨Z1229,Z4470,Z1229,Z1229⟩,⟨Z1867,Z5261,Z1867,Z1867⟩,⟨(R u113 Z2508 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z548,Z3774,(R Z7687 u128 128),Z548⟩,⟨Z1391,(R Z4761 u14 14),Z1391,Z1391⟩,⟨(R Z2052 u39 39),Z5572,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2744,(R Z6862 u128 128),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3012 63),(R (R Z7188 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z934,Z4075,Z934,Z934⟩,⟨(R u63 (R u29 Z1568 29) 63),Z4961,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩⟩,⟨⟨Z298,Z3392,(R (R Z7427 u16 16) u80 80),Z298⟩,⟨Z1138,Z4216,Z1138,Z1138⟩,⟨Z1801,(R Z5121 u14 14),Z1801,Z1801⟩,⟨(R u109 Z2364 109),Z6422,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3641,Z7527,(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z4532,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1928,Z5425,Z1928,Z1928⟩,⟨(R u49 Z2528 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z569,Z3830,Z7741,Z569⟩,⟨Z1414,Z4804,Z1414,Z1414⟩,⟨(R u120 Z2073 120),Z5620,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6910,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2873 120),Z6953,(R u65 Z21 65)⟩,⟨Z611,Z3886,(R Z7822 u128 128),Z611⟩,⟨(R Z1460 u84 84),Z4842,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2161,Z5719,Z2161,Z2161⟩⟩,⟨⟨Z178,(R (R u124 Z3100 124) u128 128),(R Z7237 u128 128),Z178⟩,⟨(R u20 Z997 20),(R Z4130 u14 14),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5003,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2277,Z6222,Z2277,Z2277⟩⟩,⟨⟨Z340,Z3467,(R (R Z7454 u16 16) u80 80),Z340⟩,⟨Z1177,Z4343,Z1177,Z1177⟩,⟨Z1833,(R Z5172 u14 14),Z1833,Z1833⟩,⟨Z2452,Z6542,Z2452,Z2452⟩⟩,⟨⟨Z501,Z3710,Z7582,Z501⟩,⟨Z1343,Z4649,Z1343,Z1343⟩,⟨Z1971,Z5474,Z1971,Z1971⟩,⟨(R u49 Z2589 49),Z6810,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2921 113),Z7009,(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4006,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z4889,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩⟩,⟨⟨(R u65 Z232 65),Z3317,Z7354,(R u65 Z232 65)⟩,⟨(R u29 Z1050 29),(R Z4150 u14 14),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1730,(R Z5062 u14 14),Z1730,Z1730⟩,⟨(R u45 Z2302 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z366,Z3564,(R (R Z7484 u16 16) u80 80),Z366⟩,⟨Z1200,Z4424,Z1200,Z1200⟩,⟨Z1855,Z5228,Z1855,Z1855⟩,⟨(R u49 Z2491 49),(R Z6625 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z525,Z3739,Z7637,Z525⟩,⟨Z1368,Z4742,Z1368,Z1368⟩,⟨(R u103 Z2024 103),Z5527,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2660 120),(R Z6838 u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2978 126),Z7083,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4049 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z4926,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2224,Z6034,Z2224,Z2224⟩⟩,⟨⟨Z286,Z3353,(R (R Z7412 u16 16) u80 80),Z286⟩,⟨Z1117,Z4194,Z1117,Z1117⟩,⟨Z1763,(R Z5103 u14 14),Z1763,Z1763⟩,⟨(R (R u109 Z2328 109) u125 125),Z6354,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z398,Z3614,Z7510,Z398⟩,⟨(R u120 Z1236 120),Z4491,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1871,Z5270,Z1871,Z1871⟩,⟨(R u113 Z2512 113),Z6754,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z555,Z3797,Z7695,Z555⟩,⟨Z1400,Z4771,Z1400,Z1400⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5592,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R Z2757 u56 56),Z6866,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3029 124),(R (R Z7193 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z979,Z4080,Z979,Z979⟩,⟨(R u93 Z1582 93),Z4970,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2249,(R (R Z6110 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z306,Z3399,(R (R Z7432 u16 16) u80 80),Z306⟩,⟨Z1143,Z4227,Z1143,Z1143⟩,⟨Z1815,(R Z5129 u14 14),Z1815,Z1815⟩,⟨(R u45 Z2386 45),(R Z6446 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z459,Z3647,Z7533,Z459⟩,⟨Z1304,Z4536,Z1304,Z1304⟩,⟨Z1936,Z5433,Z1936,Z1936⟩,⟨(R u113 Z2549 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z579,Z3848,Z7748,Z579⟩,⟨Z1419,Z4813,Z1419,Z1419⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2780 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2882 120),Z6972,(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z3975,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z4850,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2170,Z5738,Z2170,Z2170⟩⟩,⟨⟨Z189,(R (R u124 Z3104 124) u128 128),(R Z7282 u128 128),Z189⟩,⟨(R u20 Z1001 20),(R Z4135 u14 14),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1659,Z5012,Z1659,Z1659⟩,⟨Z2281,Z6238,Z2281,Z2281⟩⟩,⟨⟨(R u103 Z344 103),Z3501,(R (R Z7462 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1182,Z4350,Z1182,Z1182⟩,⟨Z1838,Z5209,Z1838,Z1838⟩,⟨(R Z2459 u16 16),Z6561,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z507,Z3716,Z7590,Z507⟩,⟨Z1348,Z4655,Z1348,Z1348⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨(R u113 Z2604 113),Z6818,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2934 113),(R Z7021 u128 128),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z4012,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4908 u14 14),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2197,Z5978,Z2197,Z2197⟩⟩,⟨⟨Z260,Z3323,(R (R Z7400 u16 16) u80 80),Z260⟩,⟨(R u93 Z1077 93),(R Z4155 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,(R Z5067 u14 14),Z1737,Z1737⟩,⟨(R u45 Z2310 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3570,(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z377 u16 16)⟩,⟨Z1204,Z4432,Z1204,Z1204⟩,⟨Z1859,Z5240,Z1859,Z1859⟩,⟨(R u49 Z2497 49),(R Z6649 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z539,Z3759,(R Z7651 u128 128),Z539⟩,⟨Z1381,(R Z4751 u14 14),Z1381,Z1381⟩,⟨(R u103 Z2028 103),Z5536,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6842,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R u124 Z2985 124) 126),Z7089,(R u1 Z89 1)⟩,⟨(R u20 Z896 20),Z4055,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1554 29),Z4931,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2235,Z6054,Z2235,Z2235⟩⟩,⟨⟨Z290,Z3372,(R (R Z7417 u16 16) u80 80),Z290⟩,⟨Z1122,Z4203,Z1122,Z1122⟩,⟨(R Z1788 u39 39),(R Z5108 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2334 45),Z6374,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3618,Z7516,(R Z404 u80 80)⟩,⟨(R u120 Z1243 120),Z4516,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5279,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2516 113),Z6758,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z560,Z3814,Z7712,Z560⟩,⟨Z1406,Z4777,Z1406,Z1406⟩,⟨(R u103 Z2063 103),Z5601,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2763 120),(R Z6880 u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3051 u127 127),(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z4088,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1604 u127 127),Z4979,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2257,Z6142,Z2257,Z2257⟩⟩,⟨⟨(R Z322 u39 39),Z3422,(R (R Z7438 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1147,Z4235,Z1147,Z1147⟩,⟨Z1821,(R Z5138 u14 14),Z1821,Z1821⟩,⟨(R u109 Z2409 109),Z6466,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z481 u14 14),Z3656,Z7552,(R Z481 u14 14)⟩,⟨Z1322,Z4564,Z1322,Z1322⟩,⟨Z1945,Z5438,Z1945,Z1945⟩,⟨(R u113 Z2554 113),Z6793,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3855,Z7769,(R Z587 u16 16)⟩,⟨(R u20 Z1427 20),Z4817,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2121 109),Z5658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6938 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36010 ok36010)
