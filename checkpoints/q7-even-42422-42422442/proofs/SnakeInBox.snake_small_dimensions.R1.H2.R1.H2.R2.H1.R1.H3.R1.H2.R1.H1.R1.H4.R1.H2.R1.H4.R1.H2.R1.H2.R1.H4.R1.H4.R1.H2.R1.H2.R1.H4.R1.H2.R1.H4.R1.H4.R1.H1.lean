import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s32039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 1302685) (lf 918839886764146704) (lf 1302685) (lf 1302685)) (node (lf 1564735) (lf 828753601303609382) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8707746009480191049784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 864791194616905758) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 7305541231908302716936) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1108015258624966764) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 1134993975838007326) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 918839888777412654) (lf 61026049810471) (lf 61026049810471)) (node (lf 1622158) (lf 7969876222341210996748) (lf 1622158) (lf 1622158)) (lf 68727329169461)) (node (node (lf 99516339626117) (lf 123158390112352) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1098963530357309448) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270018969750) (lf 9002839852772854530070) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195139))) (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 6346391615862070296604) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 101165472530488) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9002983986652628320312) (lf 1892581) (lf 1892581))) (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 7895990182247599030312) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 738665111048454152) (lf 119310502125765) (lf 119310502125765)) (lf 7449960523)) (node (node (lf 96217938911371) (lf 878297596391964716) (lf 96217938911371) (lf 96217938911371)) (node (lf 167128854790160) (lf 1008911881727639604) (lf 167128854790160) (lf 167128854790160)) (node (lf 8929188018558074372242) (lf 7231952417295469838350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880247)) (node (node (lf 10671546503) (lf 5829873768000938803216) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 1098963530625744908) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 7231952429390097743908) (lf 123709622509769) (lf 123709622509769)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 7895981168451274506268) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 108862053679174) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 9002983993249698086980) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 810737552788455440) (lf 5033287691) (lf 5033287691)) (node (lf 7181033515) (lf 6641611587432091074604) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (lf 15906676909)) (node (node (lf 44531361882121) (lf 105564794544174) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 1008916280579457096) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237829) (lf 7969669061156398088212) (lf 121510599237829) (lf 121510599237829)) (lf 1693418338862694456)) (node (node (lf 1220745) (lf 9297870661063897497616) (lf 1220745) (lf 1220745)) (node (lf 1007679) (lf 747682760227078164) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 8707836070477622345764) (lf 1810635) (lf 1810635)) (lf 3293463))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 7822338307344378200092) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 140751984877656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1044953867785797712) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000833945388945089052676) (lf 105564056289308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 7822338316140471222316) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 7231763265011608305676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1933544)) (node (node (lf 29139004465157) (lf 900819991971561526) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 9298167936022699835476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1098959680724140052) (lf 65426915254343) (lf 65426915254343)) (lf 1139544861982818492)) (node (node (lf 1286173) (lf 6641611572038928285712) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 747687708499165220) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1062940778772955174) (lf 15101305045) (lf 15101305045)) (lf 3260709)))) (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 1286289) (lf 1135012668878323728) (lf 1286289) (lf 1286289)) (node (lf 12953575607) (lf 972868789379727398) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 1153029269094957112) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 963875883977457694) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9002641686692668473352) (lf 57729259986953) (lf 57729259986953)) (lf 1108013067185733798)) (node (node (lf 7527046286980775231620) (lf 783718705078321192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015105872015) (lf 1135012670891589678) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 1044912086343876620) (lf 53331750395921) (lf 53331750395921)) (lf 139104664461525)) (node (node (lf 7822230220957683957892) (lf 954873083104755784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 698139315498287116) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 1098960780235767830) (lf 48934106603593) (lf 48934106603593)) (lf 3318163))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8264852999531353325596) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 107762542051396) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1098979471933685816) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168319113) (lf 7527091329569755938856) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 7969741112153366380552) (lf 119310502125705) (lf 119310502125705)) (lf 129758144315562)) (node (node (lf 10671480967) (lf 105564659540012) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 9298059832039456702516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 891790796914212878) (lf 64327403610133) (lf 64327403610133)) (lf 16577650871)) (node (node (lf 14429905047) (lf 864776900026007568) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 698140415144149006) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 9002839860469435924516) (lf 15101272277) (lf 15101272277)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 8264925057125391384604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 108862053924934) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 9076861041537218084932) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 900799095143424016) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 864790096044785708) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1044909887320621064) (lf 13758980235) (lf 13758980235)) (lf 139104127590605)) (node (node (lf 9731956877) (lf 918841538044854318) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1008918479602712652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 8560036929110215540756) (lf 134704738771093) (lf 134704738771093)) (lf 2072701)) (node (node (lf 14563844233) (lf 7527028265980833103888) (lf 14563844233) (lf 14563844233)) (node (lf 1548467) (lf 1044920335634071572) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1153055656032239652) (lf 1663131) (lf 1663131)) (lf 3473693))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 1108013062084804712) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1099005860212703312) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 918820090991370268) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 7896161321232462676012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 666609716033650700) (lf 121509793800333) (lf 121509793800333)) (lf 1990771)) (node (node (lf 10182981046450943836164) (lf 109964048269379) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 698140414741495816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 9076861015148939018260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17181884606)) (node (node (lf 10537312397) (lf 864790094165737488) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 90165322481691) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 8560262118987189125158) (lf 14832804045) (lf 14832804045)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 1843345) (lf 9298059812248247402512) (lf 1843345) (lf 1843345)) (node (lf 12819292319) (lf 91269867880486) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652184) (lf 972878680488017976) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 8265096195010743402526) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 639585919246123016) (lf 57730333745221) (lf 57730333745221)) (lf 15638257865)) (node (node (lf 25840603750411) (lf 105564391104552) (lf 25840603750411) (lf 25840603750411)) (node (lf 104465350082702) (lf 864791196093300788) (lf 104465350082702) (lf 104465350082702)) (node (lf 1728595) (lf 8707836057283482812428) (lf 1728595) (lf 1728595)) (lf 1135041812513980628)) (node (node (lf 30238650327047) (lf 963882476215304259) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925142) (lf 828747552983023628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 9003056025554968707094) (lf 5973401673) (lf 5973401673)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 7379454319987958022172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1153030369411907652) (lf 1892515) (lf 1892515))) (node (node (lf 11342585993) (lf 734172510832263184) (lf 11342585993) (lf 11342585993)) (node (lf 828755251310133384) (lf 954868685393788968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 7969822176946659196936) (lf 128106595131529) (lf 128106595131529)) (lf 16980484331)) (node (node (lf 1187857) (lf 918828892922937388) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 918839889314283574) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1044913185855504398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986815065)) (node (node (lf 10134659209) (lf 8264843985735028801552) (lf 10134659209) (lf 10134659209)) (node (lf 12416622761) (lf 882790748645785614) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 972867685371740196) (lf 778333) (lf 778333)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 25841275035655) (lf 8264961085922410414108) (lf 25841275035655) (lf 25841275035655)) (node (lf 7822338331541218279556) (lf 129752774836304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1098987168514834502) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 954842291477176336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 864791195556429868) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 140746615816200) (lf 1679437) (lf 1679437)) (lf 201218077835366)) (node (node (lf 1204243) (lf 105565197197364) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1135023667215827028) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 7969822183543728963604) (lf 134704470204565) (lf 134704470204565)) (lf 114852565098911132447113276)) (node (node (lf 14564139145) (lf 6641602564839673528336) (lf 14564139145) (lf 14564139145)) (node (lf 1564843) (lf 140747891441684) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 7969822193439333613606) (lf 6510321741) (lf 6510321741)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7527028273677414498334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 134150821412974) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1108019656671526992) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787525) (lf 1008892084880957468) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 7527082325669036064814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1153011673955860492) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880275)) (node (node (lf 99516339626131) (lf 116561118781524) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 882790748243132424) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 6789149499130388987926) (lf 135804250415303) (lf 135804250415303)) (lf 17249050849)) (node (node (lf 8117414155484147122316) (lf 8264952072126085890064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 1044925283906158628) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1153040263003439142) (lf 14832738461) (lf 14832738461)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 8265096187314162008080) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 101165472284728) (lf 1564831) (lf 1564831)) (node (lf 827427) (lf 140749837041720) (lf 827427) (lf 827427))) (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7046897705) (lf 7527046293573482151976) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852041) (lf 666607517010395144) (lf 48933703852041) (lf 48933703852041)) (lf 15638012073)) (node (node (lf 9731956875) (lf 963862690173468712) (lf 9731956875) (lf 9731956875)) (node (lf 3154485265) (lf 900825490670551092) (lf 3154485265) (lf 3154485265)) (node (lf 14295916691) (lf 9076473702282449567758) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428)) (node (node (lf 10256777044238822162438) (lf 1135023662652096579) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 972862741059141644) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 747687703466000420) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 864785696924467228) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 1107993270875504708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1098986069003206724) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 774698305241579536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 8265042157312772997160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 7969876220142187741192) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127639725)) (node (node (lf 1140973577) (lf 1008900885470511148) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 1135012671428460598) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 9002983963562884136974) (lf 134704738771155) (lf 134704738771155)) (lf 7852597305)) (node (node (lf 1777815) (lf 7379409277394614468624) (lf 1777815) (lf 1777815)) (node (lf 499763) (lf 1044920335231418382) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1098968476817162276) (lf 680011) (lf 680011)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 963875883843239964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1044953871208480856) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9003056051943247773766) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 711654507528044572) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 963875884916981804) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9003056017858387312648) (lf 44535388872717) (lf 44535388872717)) (lf 201218077802542)) (node (node (lf 14161191059) (lf 1135006070465912884) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9298077857433082495048) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 7969885233938512265236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153060609204256988)) (node (node (lf 1286299) (lf 7822194185559232315408) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 85222218137622) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 7969885243834116915238) (lf 6241820701) (lf 6241820701)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 9297933719155262193694) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 5239505895649074839560) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 9076861052532334362712) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 105564056305694) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154436111) (lf 7379517380278345973806) (lf 3154436111) (lf 3154436111)) (node (lf 13624729743) (lf 7969822179145682452492) (lf 13624729743) (lf 13624729743)) (lf 8389566579)) (node (node (lf 14295474325) (lf 117660629778499) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 972852294557827080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 7305739397988488773654) (lf 135804116066455) (lf 135804116066455)) (lf 17249050849)) (node (node (lf 10551960982613777399830) (lf 7822239221555506102288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 1098968479434702884) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1153055656166457382) (lf 6510338079) (lf 6510338079)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 1302673) (lf 954868683783176208) (lf 1302673) (lf 1302673)) (node (lf 4228309039) (lf 882796796832153638) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 882806689416904760) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 900825489194156062) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 630578719991365640) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 9076897092324469669996) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 774711505823563816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 954868685796442158) (lf 61026049777679) (lf 61026049777679)) (node (lf 13557612686) (lf 8707745985290935238668) (lf 13557612686) (lf 13557612686)) (lf 139104664576213)) (node (node (lf 117108525670533) (lf 138551351337084) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1107970729612066824) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 882787995705966614) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847))) (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 6420178592157042720796) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 140749837656120) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9003056044246666379320) (lf 1925349) (lf 1925349))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 101716168335497) (lf 864790095776350248) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 7969732104954111623176) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091)) (node (node (lf 10671480971) (lf 810742501865848876) (lf 10671480971) (lf 10671480971)) (node (lf 167128854757392) (lf 1135012671294242868) (lf 167128854757392) (lf 167128854757392)) (node (lf 1744981) (lf 828740402130911246) (lf 1744981) (lf 1744981)) (lf 135805995245751)) (node (node (lf 12282224791) (lf 6198808649475800924176) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 1107970729880502284) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 7305739405685070168100) (lf 15101272279) (lf 15101272279)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 8264916049926136627228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 972886379418288198) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 9076770969544670511172) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 819734301515366416) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 864786797509853228) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 8560181037701221892104) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16980484301)) (node (node (lf 5435957261) (lf 105564793757742) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 1135017070146060360) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 738671708118220820) (lf 134705007239381) (lf 134705007239381)) (lf 1693418338057388088)) (node (node (lf 1515669) (lf 6641584550441164013584) (lf 1515669) (lf 1515669)) (node (lf 417835) (lf 828747553519894548) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 9002983975657512042532) (lf 1810587) (lf 1810587)) (lf 3375389))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 8265060165114212745244) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430052551) (lf 1062977065811017832) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 1062968266563715152) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 105563585798172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 7896125292435443646508) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 639588118269378572) (lf 130305886871749) (lf 130305886871749)) (lf 2097388)) (node (node (lf 46731190509573) (lf 918834384642531382) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 698134917183275016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 8560262109091584475156) (lf 48934106488855) (lf 48934106488855)) (lf 17249001663)) (node (node (lf 10478164998020038606868) (lf 864786795630805008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 828752501791981604) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 91266847735846) (lf 15101305037) (lf 15101305037)) (lf 3309861)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 1581213) (lf 7527172381168909221904) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 972868787232243750) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 7969885253729721565240) (lf 15101305049) (lf 15101305049))) (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 3825541157) (lf 1008911880251244574) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852101) (lf 1152998479547695112) (lf 48933703852101) (lf 48933703852101)) (lf 1908841)) (node (node (lf 7527046286980976582788) (lf 819747502097350696) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780147877691534) (lf 7527172397661583638574) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 1062926485121794060) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461493)) (node (node (lf 1237015) (lf 1135017068199903304) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 698140415009931276) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 8560262110191096102934) (lf 5973401685) (lf 5973401685)) (lf 3326211))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 9297870667660967264284) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 972885277557686299) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9076897063737167347768) (lf 1925351) (lf 1925351))) (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160357) (lf 7822239234749645635624) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 8560036922513145774088) (lf 128106595147913) (lf 128106595147913)) (lf 1941613)) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (node (lf 51132995510293) (lf 7969885230639977381902) (lf 51132995510293) (lf 51132995510293)) (lf 1112522164304265398)) (node (node (lf 100615985488007) (lf 7379400270195359711248) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 738675560569667598) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 882795692287361060) (lf 14564368585) (lf 14564368585)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 864790094971043868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 140750776918086) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1153055658179723332) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 900809545336029200) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7527082324569524437036) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 74774173319176) (lf 1925323) (lf 1925323)) (lf 139104127590573)) (node (node (lf 9731956873) (lf 963865983540813870) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 1135019269169315916) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 7231952420594004721684) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050675347548)) (node (node (lf 1515657) (lf 7822176171160722800656) (lf 1515657) (lf 1515657)) (node (lf 1548459) (lf 1062934734143586324) (lf 1548459) (lf 1548459)) (node (lf 120960373571738) (lf 7231952430489609371686) (lf 120960373571738) (lf 120960373571738)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 8265105201110486532124) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118210990497927) (lf 129752774852716) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 140753058463824) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 954848888547205148) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 6715425586424339398702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 675616915288408076) (lf 130305886822541) (lf 130305886822541)) (lf 7986913395)) (node (node (lf 10182981059645083369476) (lf 112163071557667) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 738675560167014408) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1153055654958497812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2097342)) (node (node (lf 12684861581) (lf 7379508356586416799760) (lf 12684861581) (lf 12684861581)) (node (lf 12953559221) (lf 90170356006948) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 8707836071577133973542) (lf 16980353237) (lf 16980353237)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 1843393) (lf 7896125277042280857616) (lf 1843393) (lf 1843393)) (node (lf 1564855) (lf 1098969578946330662) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1044936275599687736) (lf 843877) (lf 843877))) (node (node (lf 9740061023700435124228) (lf 3424633) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 6420241649148895789096) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 7969633025762309292040) (lf 48933166948361) (lf 48933166948361)) (lf 15638257833)) (node (node (lf 81604190059559036492267526) (lf 900812289282998307) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 104465350049934) (lf 7379517383576880857140) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839167571) (lf 9076861010750892507148) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596)) (node (node (lf 47832447049751) (lf 1008918473160097859) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 882790748511567884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 9076861016248450646038) (lf 6510288981) (lf 6510288981)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7527028272577902870556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1062957274601717828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 972885277557784644) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 711647910458277904) (lf 13490069641) (lf 13490069641)) (node (lf 1044936279962468516) (lf 963875884648546344) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 8560117987306438590472) (lf 128107668906121) (lf 128107668906121)) (lf 15906726093)) (node (node (lf 9346855575561) (lf 918828887084392492) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 954868686333313078) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 78072708202510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815033)) (node (node (lf 12416376981) (lf 9297861653864642740240) (lf 12416376981) (lf 12416376981)) (node (lf 12953526441) (lf 891797947900542990) (lf 12953526441) (lf 12953526441)) (node (lf 761939) (lf 1044925280483409956) (lf 761939) (lf 761939)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 900825489059938332) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 10402775120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 140750776565830) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 963849490866397200) (lf 24740957888523) (lf 24740957888523)) (node (lf 3020201997) (lf 900825490133680172) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 8560262102494514708488) (lf 59928551710789) (lf 59928551710789)) (lf 1648378493627318318)) (node (node (lf 1543675923) (lf 105565196410932) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1008923977160851542) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 8560117993903508357140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304224719085)) (node (node (lf 972878684649324680) (lf 864785696119160848) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564827) (lf 738675561106538518) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 8560118003799113007142) (lf 8389402717) (lf 8389402717)) (lf 3440927))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 864785697058684958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 135250333057134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 140753863868496) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 1134992876326379548) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 7822230230848925761582) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 747674509326467084) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 116561118134339) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 891797947497889800) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 7969741119849947774998) (lf 119311441649815) (lf 119311441649815)) (lf 17249050817)) (node (node (lf 1302559) (lf 9297969740255699828752) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 1044925281758674980) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1044926380397887526) (lf 16980353181) (lf 16980353181)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 972878684984377400) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 8560262128882793775160) (lf 876647) (lf 876647))) (node (node (lf 9740205152083120300038) (lf 3187075) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7046766601) (lf 864786797241417768) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 675614716265152520) (lf 57729796874249) (lf 57729796874249)) (lf 1049465172316979368)) (node (node (lf 9731956871) (lf 1008898686447255592) (lf 9731956871) (lf 9731956871)) (node (lf 3154452497) (lf 918839889180065844) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 738668409583337486) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 10671546515) (lf 1135024762163740739) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 1044920335097200652) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 7969741127546529169444) (lf 123709622509781) (lf 123709622509781)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 7379472334386467536924) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 140750642249755) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 140750642348100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 878296495001272336) (lf 1138699) (lf 1138699)) (node (lf 1044936279962452104) (lf 7822338313941447966760) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 8560172030501967134728) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307900154029)) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 918844288031883336) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 9076861011850404134926) (lf 134704470319301) (lf 134704470319301)) (lf 7852466233)) (node (node (lf 12416376969) (lf 7526983229984559317008) (lf 12416376969) (lf 12416376969)) (node (lf 499739) (lf 1062934733740933134) (lf 499739) (lf 499739)) (node (lf 1007699) (lf 1107975676206120996) (lf 1007699) (lf 1007699)) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1008911880117026844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 1062968269717995608) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 1153049061244076102) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 756694358065217564) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 1008911881190768684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1153049057083326472) (lf 59928820162573) (lf 59928820162573)) (lf 17248919785)) (node (node (lf 7748434236364146507923) (lf 105565330522147) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 9298167929425630068808) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 8560181044298291658772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609204256956)) (node (node (lf 1302683) (lf 7895981161854204739600) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 1044920335768289302) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369933) (lf 8560181054193896308774) (lf 8389369933) (lf 8389369933)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 6641611579735509680158) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 5460866824533992112136) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1153055659521900632) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 105563720015902) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 7527091332868290822190) (lf 7449468967) (lf 7449468967)) (node (lf 1654982) (lf 8707691942095406694412) (lf 1654982) (lf 1654982)) (lf 8389566549)) (node (node (lf 12147925125) (lf 123158187999267) (lf 12147925125) (lf 12147925125)) (node (lf 93696104703966975552176150) (lf 1044920334828765192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068102) (lf 828744800177422358) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249050817)) (node (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 1107975678689460260) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 7305793459875714990136) (lf 6376054815) (lf 6376054815)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 1581215) (lf 963875883037933584) (lf 1581215) (lf 1581215)) (node (lf 4228309023) (lf 891803996086911014) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 9002893914660080746552) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13355901063) (lf 3260783) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 918839887703670814) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 7969624018563054534664) (lf 57730333745223) (lf 57730333745223)) (lf 16577781927)) (node (node (lf 7527046280383705464964) (lf 774711499381112872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 963875885051199534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395977) (lf 891789697402585100) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181)) (node (node (lf 117110136348821) (lf 138551351017539) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 140747891343368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 7969885235038023893014) (lf 1777753) (lf 1777753)) (lf 3260675))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 864778000342958108) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 140749837393976) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9003074058645175894072) (lf 1990885) (lf 1990885))) (node (node (lf 9731907717) (lf 3441021) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160359) (lf 864791195287994408) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 9002749773083725561864) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059)) (node (node (lf 11745222795) (lf 810742495423397932) (lf 11745222795) (lf 11745222795)) (node (lf 167128720539664) (lf 7822320306140008218676) (lf 167128720539664) (lf 167128720539664)) (node (lf 64327403610181) (lf 7969822180245194080270) (lf 64327403610181) (lf 64327403610181)) (lf 16577781975)) (node (node (lf 14429708439) (lf 6346382602065745772560) (lf 14429708439) (lf 14429708439)) (node (lf 101717107974313) (lf 140747891376140) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 828752496758816804) (lf 14564384969) (lf 14564384969)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 6641611578635998052380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 1044943975603830854) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1153040265016705092) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 105564056190992) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 7379481350381815316524) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 1153030365385375752) (lf 1679563) (lf 1679563)) (lf 16980484269)) (node (node (lf 5435957257) (lf 900827139535339566) (lf 5435957257) (lf 5435957257)) (node (lf 93089501971846011145191444) (lf 954875284074168396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 747678907372978196) (lf 134704738771141) (lf 134704738771141)) (lf 1693417238545760312)) (node (node (lf 1777813) (lf 864783497095872528) (lf 1777813) (lf 1777813)) (node (lf 94905178124558540946620442) (lf 882790749048438804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 9003056033251550101540) (lf 1728715) (lf 1728715)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 9298077833243826683932) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 127553751597160) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1098997064119550032) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 900809546141335580) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7969633027961332547596) (lf 112713566560397) (lf 112713566560397)) (lf 2097384)) (node (node (lf 46732801187861) (lf 1135007169977540662) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 698136016694919176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 9002983966861419020308) (lf 65426915254295) (lf 65426915254295)) (lf 2097398)) (node (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 882795697320525860) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1098969576328790054) (lf 16980386013) (lf 16980386013)) (lf 3326245)))) (node (node (node (node (lf 286727) (lf 3506487) (lf 286727) (lf 286727)) (node (lf 1843357) (lf 7822320286348798918672) (lf 1843357) (lf 1843357)) (node (lf 1581247) (lf 1044926383417786406) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 8560181064089500958776) (lf 17248821469) (lf 17248821469))) (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 2751766537) (lf 1135012669817847838) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 7231763262812585050120) (lf 57729796874309) (lf 57729796874309)) (lf 7047028777)) (node (node (lf 1171471) (lf 105564390883363) (lf 1171471) (lf 1171471)) (node (lf 104465350082726) (lf 7822338317239982850094) (lf 104465350082726) (lf 104465350082726)) (node (lf 1513262256791060552) (lf 1098955282677628940) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 139104664330421)) (node (node (lf 30238650327059) (lf 1135017065582231619) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 738675560435449868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8707836062781040951318) (lf 53332287348809) (lf 53332287348809)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 6346436651858344083484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 972885282054144068) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1153055657374416952) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 128104447385737) (lf 900825489865244712) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9002758780282980319240) (lf 128107668906181) (lf 128107668906181)) (lf 68726792233005)) (node (node (lf 11745353871) (lf 900814488306475052) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 9298167918430513791028) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 8560181040999756775438) (lf 64327135043605) (lf 64327135043605)) (lf 7986913385)) (node (node (lf 7896026205551422750854) (lf 7526974222785304559632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 747682759824424974) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272265) (lf 891802891542118436) (lf 15101272265) (lf 15101272265)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 864791194482688028) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 118757658394704) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 972886377069412422) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 900799095143686160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 7822230229749414133804) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 1098953083654373384) (lf 1663115) (lf 1663115)) (lf 139104127393965)) (node (node (lf 9731940489) (lf 1135002771931029550) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 963886881375436884) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 7305739396888977145876) (lf 121510330671253) (lf 121510330671253)) (lf 14020088513050675216444)) (node (node (lf 1777801) (lf 7895963147455695224848) (lf 1777801) (lf 1777801)) (node (lf 1548443) (lf 85222084165652) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 7305739406784581795878) (lf 1810525) (lf 1810525)) (lf 3522845))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 6420223629252828135454) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 1099008061853302892) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1108015258624950352) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 963856087936163868) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 864790096179003438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 6125057699778824273932) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691)) (node (node (lf 12147925139) (lf 112163072270412) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 747682759421771784) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 738672807629848598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2015422)) (node (node (lf 14832345229) (lf 7527082309176361648144) (lf 14832345229) (lf 14832345229)) (node (lf 12953559213) (lf 90168208523300) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 972868786359828518) (lf 14832803997) (lf 14832803997)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 1008911880251736208) (lf 8265060158517142978576) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12819226783) (lf 140748629696550) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1062950674377605176) (lf 876645) (lf 876645))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 864785697729773608) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8559928836122088685576) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481)) (node (node (lf 9961448974183116652550) (lf 900812289283219496) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 7527091336166825705524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 7305586271203111387150) (lf 14430150867) (lf 14430150867)) (lf 1135041812513849524)) (node (node (lf 10256632915856606773254) (lf 1135019264605519939) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 891797947766325260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1153055655092715542) (lf 5973385289) (lf 5973385289)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336097181701) (lf 107762542297156) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 1044942872669454404) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 756694357259911184) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 1008911880922333224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258756) (lf 9002839845076273135624) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15906726061)) (node (node (lf 1140973581) (lf 918841537910636588) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 963875885588070454) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 140747018469390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986683961)) (node (node (lf 1237129) (lf 6346391609265000529936) (lf 1237129) (lf 1237129)) (node (lf 864792845495992488) (lf 85221681266702) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778323) (lf 1062939679261327396) (lf 778323) (lf 778323)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 918839887569453084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 135250333057104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8560262136579375169606) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 1134996725959720976) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315234853) (lf 918839888643194924) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 9002983960264349253640) (lf 59928551710733) (lf 59928551710733)) (lf 1648378493627318318)) (node (node (lf 3422724115) (lf 900818892459933748) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 1135024766727454806) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 9002839851673342902292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224719069)) (node (node (lf 237595) (lf 7379472327789397770256) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 747682760361295894) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 9002839861568947552294) (lf 6510321693) (lf 6510321693)) (lf 3473695))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 17181139054) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 9003056061838852423768) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479126669) (lf 756694358199435294) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7231952416195958210572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1108019665060905138)) (node (node (lf 10537312389) (lf 117660629778467) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 85221278613512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 8560036930209727168534) (lf 135804116164807) (lf 135804116164807)) (lf 2105569)) (node (node (lf 10551816850382935736334) (lf 864791193677381648) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 1062939682415673380) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 9003056034351061729318) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 9298167898639304491024) (lf 352291) (lf 352291)) (node (lf 17248559293) (lf 1044936279022436408) (lf 17248559293) (lf 17248559293)) (node (lf 843843) (lf 8707836081472738623544) (lf 843843) (lf 843843))) (node (node (lf 9740205152083120300036) (lf 3219847) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 6125057697579801018376) (lf 57730333745161) (lf 57730333745161)) (lf 1925227)) (node (node (lf 10671497359) (lf 1134999476013858856) (lf 10671497359) (lf 10671497359)) (node (lf 3020234769) (lf 954868686199095348) (lf 3020234769) (lf 3020234769)) (node (lf 14430134419) (lf 747675608838094862) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 12282159251) (lf 1135030262339436640) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 1062934733606715404) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 8560036937906308562980) (lf 119311441764553) (lf 119311441764553)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 140750642962500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 8560262135479863541828) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 783715955024183312) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 9298077839840896450600) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 1153029265873731592) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16980484325)) (node (node (lf 5435957263) (lf 1135001672419401772) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 954873085050912840) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1098956382189502478) (lf 117112149942421) (lf 117112149942421)) (lf 7047159865)) (node (node (lf 14563860617) (lf 7822131135164449013776) (lf 14563860617) (lf 14563860617)) (node (lf 1007677) (lf 85221681512462) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 140748494864420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1135012669683630108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 118757658574936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 9076861042636729712710) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888517) (lf 774708756574732316) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119232770189) (lf 1135012670757371948) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9076861008551869251592) (lf 59928551661581) (lf 59928551661581)) (lf 17181802728)) (node (node (lf 1220629) (lf 105565331415094) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9298113888429124780108) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 972858889278717972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153060609204125884)) (node (node (lf 1269907) (lf 8264916043329066860560) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1062934734277804054) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 972868784883367974) (lf 6241755165) (lf 6241755165)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 864786796570329118) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 6789032397843495747592) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9076861061328427384936) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468943) (lf 8264961095818015064110) (lf 7449468943) (lf 7449468943)) (node (lf 13557612686) (lf 9002839847275296391180) (lf 13557612686) (lf 13557612686)) (lf 8389566517)) (node (node (lf 14295408773) (lf 123158188548192) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 1062934733338279944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972895731106496662) (lf 7969822184643240591382) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162371)) (node (node (lf 10671546511) (lf 9297978747454954586128) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 140748495478820) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 882806687403638840) (lf 1843297) (lf 1843297)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 1843359) (lf 1008911879311720464) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 91269867634726) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 9076680890955053170744) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 954868684722700318) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 8559919828922833928200) (lf 48933166964745) (lf 48933166964745)) (lf 15503777959)) (node (node (lf 7527046286980976582794) (lf 878296496611885096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 1008911881324986414) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 972854491232206860) (lf 44535388905489) (lf 44535388905489)) (lf 134706483601589)) (node (node (lf 117110136283269) (lf 918844280247222339) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 140746616168456) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 8560181045397803286550) (lf 53332287348821) (lf 53332287348821)) (lf 3293443))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7822131141761518780444) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 891820488761327684) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 9076861034940148318264) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 7379517376979811090472) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 747672310303211528) (lf 128107668906183) (lf 128107668906183)) (lf 15772246187)) (node (node (lf 96217938911367) (lf 105564660326444) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 7896107282434980642868) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 882783597659455502) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 14429642887) (lf 6715317483540607893520) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 698139315632504846) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493385) (lf 8560118002699601379364) (lf 123709622493385) (lf 123709622493385)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 864786796436111388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 1062958374113345606) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 9003056050843736145988) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 105562780491792) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 7527055302971760164908) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 972852292208951304) (lf 15772262603) (lf 15772262603)) (lf 15906480301)) (node (node (lf 79724190736521) (lf 918829986596020270) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 963882483328925772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 7969741118750436147220) (lf 119311307415701) (lf 119311307415701)) (lf 1024123)) (node (node (lf 12416360585) (lf 7379454313390888255504) (lf 12416360585) (lf 12416360585)) (node (lf 1564861) (lf 85222083919892) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 9076861023945032040484) (lf 1728667) (lf 1728667)) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 127005875314855) (lf 7896161312436369653788) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 1099005862830047336) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 140751984590928) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 900805692213452828) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884109) (lf 9298077842039919706156) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 8559928838321111941132) (lf 130306960629957) (lf 130306960629957)) (lf 17181802728)) (node (node (lf 10182836931262867980292) (lf 109964049014856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 698139315229851656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 9003056024455457079316) (lf 65426780905495) (lf 65426780905495)) (lf 17181884606)) (node (node (lf 85837127663780156267462668) (lf 6715425569931664982032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 891802896575283236) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 140748629082150) (lf 15101304989) (lf 15101304989)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 1581201) (lf 8265042144118633463824) (lf 1581201) (lf 1581201)) (node (lf 12819292335) (lf 1062940781927301158) (lf 12819292335) (lf 12819292335)) (node (lf 17248821465) (lf 9002902921859335503928) (lf 17248821465) (lf 17248821465))) (node (node (lf 40133315338247) (lf 3252619) (lf 40133315338247) (lf 40133315338247)) (node (lf 7046766629) (lf 7896161313535881281566) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 7305550239107557474312) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440)) (node (node (lf 25840603766799) (lf 105564391890984) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218677297294) (lf 8265096203806836424750) (lf 96218677297294) (lf 96218677297294)) (node (lf 1513254010118275088) (lf 140746884251660) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 134705544077493)) (node (node (lf 47832446984211) (lf 954875276826345539) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 747682759690207244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 9002983967960930648086) (lf 6510288983) (lf 6510288983)) (lf 3416479))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 864783497901178908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 972885279906660420) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9002902928456405270596) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 12886237251) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160329) (lf 918839888374759464) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 828737103596027912) (lf 119310502109321) (lf 119310502109321)) (lf 13429720636300764741676)) (node (node (lf 6420178585566483398790) (lf 900827139401121836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 900825490804768822) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 972855590743834638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913337)) (node (node (lf 1237141) (lf 7822122127965194256400) (lf 1237141) (lf 1237141)) (node (lf 12953526453) (lf 828747553117241358) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638600) (lf 8560181053094384680996) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 127553751547984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1044943972181082182) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 918813493921603600) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 1107960283043332104) (lf 15772246155) (lf 15772246155)) (lf 9298226494919463764140)) (node (node (lf 79724123619464) (lf 819754099167117364) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 1008922877649223764) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 828743700665794580) (lf 134705007206549) (lf 134705007206549)) (lf 14020088513050138345532)) (node (node (lf 1777849) (lf 8264898028930557345808) (lf 1777849) (lf 1777849)) (node (lf 1564851) (lf 1107970730417373204) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 828753596270444582) (lf 6510321749) (lf 6510321749)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 864783498035396638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 1108015261108060268) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 134148204118096) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 1008895937198424092) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 7379508373079091216430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 738667310071709708) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662547)) (node (node (lf 14295408787) (lf 112163071557699) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 828747552714588168) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 7969732112650693017622) (lf 119311441748167) (lf 119311441748167)) (lf 2105597)) (node (node (lf 103914386137229) (lf 7822230214356251344912) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 972867689868099620) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 9002983976757023670310) (lf 16980353229) (lf 16980353229)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9298077826646756917264) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 882806692436803640) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1098979471933440056) (lf 827459) (lf 827459))) (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 7379472340983537303592) (lf 3825541129) (lf 3825541129)) (node (lf 57730333810761) (lf 1152999579059339272) (lf 57730333810761) (lf 57730333810761)) (lf 15638241449)) (node (node (lf 96216999387275) (lf 900827139132686376) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485289) (lf 8264961099116549947444) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 7969669057857863204878) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292)) (node (node (lf 10256777031044682629126) (lf 963886874261880899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 85221547048972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 6789149506826970382372) (lf 6510288969) (lf 6510288969)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 6715389547731715719196) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 1098986071620747332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 1062957271447371844) (lf 1990851) (lf 1990851))) (node (node (lf 13490266249) (lf 774708755769425936) (lf 13490266249) (lf 13490266249)) (node (lf 8560118005452542083208) (lf 1135012670488936488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972888033719779464) (lf 882780299124572168) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127639757)) (node (node (lf 44531361898509) (lf 963864884029186092) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 1008911881861857334) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 8560262105793049591822) (lf 119311307530437) (lf 119311307530437)) (lf 7852597337)) (node (node (lf 1515671) (lf 864777999537651728) (lf 1515671) (lf 1515671)) (node (lf 516157) (lf 972862741193359374) (lf 516157) (lf 516157)) (node (lf 778315) (lf 90167336108068) (lf 778315) (lf 778315)) (lf 3293461))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 954868684588482588) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 17181139024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9002983994349209714758) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 1134986279256612880) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 954868685662224428) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 1153040260990173192) (lf 59928820162629) (lf 59928820162629)) (lf 201218077835310)) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1135030264285593696) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 882786896194338836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719037)) (node (node (lf 253979) (lf 7527046280379342618640) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 882790749182656534) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1153022670817132582) (lf 8389369941) (lf 8389369941)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 7822194193255813709854) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 140753998143606) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 9003074076237361938520) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 774708756708950046) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468879) (lf 864791195690647598) (lf 3154468879) (lf 3154468879)) (node (lf 1062970472097415308) (lf 828739302619283468) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007157)) (node (node (lf 12147990677) (lf 117660630409302) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 972862740790706184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 7231952421693516349462) (lf 118211661586583) (lf 118211661586583)) (lf 2105537)) (node (node (lf 10551960965571011592206) (lf 7379517363785671557136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 90170356252708) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 9076861025044543668262) (lf 6510338135) (lf 6510338135)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 6198817663272125448220) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1062950677531951160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 972878681964478520) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907719) (lf 3375485) (lf 9731907719) (lf 9731907719)) (node (lf 92919941079177) (lf 7527055300772736909352) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 6789140484234552836104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939)) (node (node (lf 11745239183) (lf 783720904101576748) (lf 11745239183) (lf 11745239183)) (node (lf 1369119578441187344) (lf 963875885453852724) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16309182611) (lf 9002758783581515202574) (lf 16309182611) (lf 16309182611)) (lf 16577880279)) (node (node (lf 14429642899) (lf 1135030259721961539) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 85221547294732) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 9002758795676143108132) (lf 14564384981) (lf 14564384981)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 7822194192156302082076) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 140750642700356) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 8707836088069808390212) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 810727101253836816) (lf 5033271307) (lf 5033271307)) (node (lf 3154468875) (lf 8265096200508301541416) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296242312) (lf 891787498379329544) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676941)) (node (node (lf 1140957193) (lf 105564793585699) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 963880284305670216) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 675621313334919188) (lf 134704470319253) (lf 134704470319253)) (lf 1693418338862825528)) (node (node (lf 14564139159) (lf 8264852992934283558928) (lf 14564139159) (lf 14564139159)) (node (lf 516147) (lf 738675560972320788) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8560262117887677497380) (lf 1810643) (lf 1810643)) (lf 3277079))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 8265042150715703230492) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 140751985139800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1153055658313941062) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1153055654153191432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17181802728)) (node (node (lf 29139004465171) (lf 105565330628662) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 9298167931624653324364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1062930883168305172) (lf 1761367) (lf 1761367)) (lf 1153060608667254972)) (node (node (lf 1269899) (lf 9297933711458680799248) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 85222218383382) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1044926379995037734) (lf 8389369885) (lf 8389369885)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 864790095105261598) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852103) (lf 7231754255613330292744) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 1153055660595642472) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 963857187447791646) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 900825490267897902) (lf 25841409253391) (lf 25841409253391)) (node (lf 1654926) (lf 882782498147827724) (lf 1654926) (lf 1654926)) (lf 7852433461)) (node (node (lf 14295670933) (lf 123158187999299) (lf 14295670933) (lf 14295670933)) (node (lf 101717107957927) (lf 85221278859272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068054) (lf 8560117995003019984918) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3187075)) (node (node (lf 855771350710796430) (lf 900825488254631952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 140748495216676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600517712) (lf 7969876246530466807864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p32039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c6d54ff78cfe10ac25384730ae615c46b68dbb00c6026c3cf879710b6226c3f787b91fea366410d867906e6096a7fac67f0856129c23985711b7615cc6b682231fea0dac1b88ec3054a36927fac67f0856129c23985731ada018c2af819902a63fb60e28d429ea736cc6d68f531fda36ca7ebc0591fad3fbe38b85230a8a3fba7f9c21b0cf6096a7f8c6811e113fbe21d8daa9fdb3fb43398db69fdb3f9c79d4feb9146217c3004fe98d3e1b4a7f3c033007600dc6a18dab0a8e10a432b8fd7895a11527a4c21b06da3d2404d4f539b5a019c6d88fd71b4a3f9c6cc82230d020a9413883831ea53f9e7ee8dac9fcb0be412c4fd780ce108c39a873b013636ec6dc87a10f3e19f4376881710b620c43f78fe11b323f941c58fd71ad93f96211872b0abe3f8e6db867308bd3f86211821b0cf6096c22f836b0abe1caa7efcdad1b62019c7a9cdbb1ea63f627eec06701363f6e3d0881710623d327ecc4230cee158422f4fd78ac6116a7eac1cd1b613f4e6d881cf1b493f4600c80270cc2151422a4fbd9f7a02627e7c89b0f2e02627e6c09908421e643d0889d102e2074418843b08be148c2af85ae9f97205c4184fc982a6350a7e3c85b0fdd3f1644586d49f873d2c796886c9f8300dc0d78d429f7f0bec12c452588421934292843a9f7b1e8440b88311e953eee1a0816a9f73108c22d4fb7826204e468d8f5b09ca13ea7dac423105a116a79bc42b094a3cda7d9c59f1f6314542bf4faf823e346a7d6c6ed0cc218ea7d5c1c11a853ea6293843a9f4f3e7c7d0cfa103313a362148e8c9f4b07a47ad4fa3807200d467741978846117c0cb8fa186d220b27cfc6770ace117a7cec87101323e6e42d879e872b1a0c03d847287270e4c1e783949f3301240a38f669f2f195434d4f9580d202f400b4f2784323c9a7c9c711065e1c527c8c88f0f593e3e2b984729f1b09647c5c9f301313e2610d815306da096c0cc87ed06d3221c3df436586d20f241b24f8788c615ea761c0871d853e160bc85ed0aad3e0e20b876a9f032c8c1f38ac89eff088402982428e33131427e47158e32189438a4f7d914e1fce44687f29ef71bf437f8b509ef3140427d80cb025d3dde332824a8a7b14f42e54f75818604027b9c6ed0e253dc637686610e253dbe207838c9ed73dac7b88f6f1cc13dc67b58e129edf1cec7344f6d902e21ca117c219007e0b641174f6b9ed6399439c8e109ed71cf439b8e169ed3030c0974f67818604127b2c6ed0e2d3d8e1118f618d0a09ca7afc4290bc2178c22b4815878a206440a480b912a202a7aec2eb05e60b140814f5b8186040a7acc1df03b2040a7abc5170de93d5611282c500613d4e79c809a9e77019c79d4f5186de096a7a7c0250c753d3633d8f4b884611727a4c25b13e721a43cb49ef9e9227cc37d89ee9e931bf437f8a1a9e8f025c3eec7dd1e8b22743cc47fb911e1fea7a1c68f04b23d06434886c9e7f226c3fb4f3d9e5a20ea79dc42308ba025c79cc82711361e5a421c89510853cde02784549e6b18ec37885ca9e67005c3ed889b0ef9228610c8eb704651e3e450878f10be180a449c8a50e821e463c888929e63174c3a54f2f884210e2796c89b104d3cae10c822e8e971d1c3a54f298842190c24684388ddf1bbc2e54f27867a191402182309e4b0b0c064812e9e471c343ae4f21834a07fa085c4190ed5041e083801b02153c7e2f4843f09dd1c0e38487030c753c761f386ad0e9d3c6e206876a9e3315b478bceb90fa53c560ea86030a52078a789c5ef0ebd3c463ae875f0dda196c31d4f0f844201343318355055209223c1c0170f061e02786c4170ed93c2e32b844e9e13088c1c082a504e13c1e322822e8f6f104c3b347898f121eda782c6830fc93c0e2b884729e0314ec2a585ca9dff17f410a4efd8d0209c277dc0c9060e04ba77cc5e909e53bde214822100b600c277ac5150b953bce32e84e7089d3bc632e84e708ad3bbe2f485ca9ddb22743d9487f913621fa5decbbd0b953bae332805b08a53ba642d88229d7722743ee47e58dda1caa3c6c78d0fc903360ef80cc909f221c42747cf9d761f3a773c5e31dcb13142774ee3847a00c276cced90f9d1e563e7879510ba1812770c2730d0a1db276fc68504e13b7611182729db704b41884ed9915a21720bec16f02fa00c276bc12d05860c4276ac5e90aa93b4e75f86049da3088c34382729d9f1dbc766c77716ad1e9e44787a68f6b1ed40b54ecb8eea1ddc5a44ec9910e1ed243cc88f10f13b1e37687109d8b227440e4ec38d0e09c2424c8ad10913b063e2885e9d7f1f5c42f4ebd90923aee456889e9d731e444254eb79046216c3f14eb587da3a8a759c803112a1f1a758c81d113a21ba757c6fd07c61d32756c803112a2292755c2c306193aa630388a89d4f033c3558ea29d3f0f8474f431587aa0c52752c225044e0f6a751c2c305dd3a861fd86cd0ec13a3e3a38e8e9d3f1d1c2ef86fd0e991f1645187c49d3b08d41f982e89d3710b421785ca9d33162c28985329d2f144c2b64e9586563a4e16183f307b53a460ea85df03c53a3e2ef874c9d1b198422a486991361f9a3bfc77f10d2187a3fac88d0fe93a2e0ab80309d1314542ab47d7914622823e5c8ad0f9d1e4e43387d68c130fcc17546078f261f2a2d8c6090b62181a743c6a907b2172a742c4cb09f5) (ReplayFast.packedGroup 6 0x195c02a84a308a6115427487af006140ce09c8d1a9feb1e5c44d87b91fe94056061867f085636c480a8dab00aa128c01884730a3a15fa7e7c63100613f06033809b1b7640cc6cc90371ada3f047e7503788460dcc7cf8ff31f8f3f1c4174fcf813636ec0338fcf0ced40ce04d8dbb0446019c5f58139027e346c67780c30cee209c44d8797206600cc01d80371b56350c21490359f4a00c427484e502b2172a819c067013119de33b8f4aa05f13ac229502b827e33bc01d80371b56350c2758fa48137402c04d4fdb89d213942e5409b9fb636b4215867d17d604fc677809b007600dc6d58d4309463e9423984e909ca40162ba85ca8137026c6cc8065200a02627edc09b1b3201948178db11fb601948158da52063070c04c80371a8540ae03290309f6b3ed4815503181323ed60028fb51f8235b27dac06506da158c0cc87bf110e3ed2817c09b1b3201947ed8fe7013140b681580370ead40ae03290299e9a3f3e7e78826a04f14b46dc502380a2350a04dcdb50136408c6d65025903a4052811cf031b62088c33e8beb027204fc68d8cef1fc636ac01d90151046207442d889d11121e6404c80631ada0e2c13982f51b6e1a7c36b50158076108409f8cef087210ec26885271f4a350a7f1c65709463f2a781c42b0cfa129c781409b844636d433e842300ce026c137827106d60e2c6b69015013200147f38db10ac606643df8887105a3f8a80ac2f50f42205c4458db70d3e19cc36a4fcd8ce63d2a7d2c051026204e47d28d1a8137019c211813117d604e409f8d1b19de030c04d8db10d2e1a647e58dab007602643cc889d103a10e421d84d10a4e350c0f4805102053f2e0618223085201542298455006213a427287af8a32172a29fcfcb08b5026e6de8beb0d2e1a6404d8dab1fce019c3078db70ce63f3204dc42900aa114c22a84e909ca14dc2e540139b66004c04d9019013609d431e82230d0209c434d836b0f5e36ec14b8da51e1235b429f90139b563f7e3248fde8a7f12b42518db10a7e36b23d7c6810446026c13a87ae9fbf402c6da4fd980ce3f6204dd00b01353d4e1c3838907b523263098f3a8c8f3d4c6dc409b8c7a18643098db50c8e19246dc8dab0852232433f9021094611cc7ef8db1202636ec04d8065202a366204dc09b0f3e216c3f790152012366280ac2a50e6a3692809c67f0852128c2398db517d615e42ba8d6d00c6026c3d0881711163ff48018d989ffb1bb421482231f5a132c2e586e30a963ff27efc55f0946408421485451fae15cc2b884551e16350c6b68dbb00aa1314031809b02a613cc3cb85ef11361c543dc83b103320dc46d248c98c2e36b40338fe10cfa36ec7ef8fe7012e1e8440b883111913f860338db50c9236ac3238db90c7a185c30990131b6202743d0881710623f646dd8f538dda185c30987a10f3e205c42d88310fde117c7f0855f0ac63d4c6cc501380ce10a47f384ad0a8a025c22a8f0b0f42007c02a88171062117c2af85af0bc613cc2638fad1b7623267cf835b837235b2009cdb300260d6a2a7c063119114fe33b90128027402c00941ef844609c2009d019202a004c29f8dbb04ea40846d58db10cfe10ac6da822304e209bc14b836b081e3694784837f1ada15940f7453f84ea40846d5803b1b62408c6cc8065050a36942a7853ea04719fc13a82230f5f1ebc13850218cfe128c7d7c6570d3507be0318beb084200ec04a87990f2e227444d881d0f72149421c843b033236e426e85230a4e05446778d4300a20d5c0188189018a07bc1ed47af87061eba464c03b0a4a153e2a780948f5f0a5c6d24013a02a19fc2158db504ea129c239869b1f2e15cc2b886290cae36e46b68dbb1b561bac0318421002609bc80c401385ea36dc34f86710daa2204445889d102e21ac3d7861f0026232408a8faea03f000c08a501d8daa216c44450159b5a0a5c80a8da4a03715441ab8716a02b09d480a901985023662809c0670846158c809845ea02f019c7ed8094a02b019c21182230d023c241388d6d06d60e0c6dd8f9f0ace404e413882d1136221c3cb87bf012a00140cc50118f3e216c3f790089ea319e47a8409d8136000404e500f870609c21adcdb320160d6a7ebc4291fad3fbe3768fee9fdb14b47f6500d8dda1d4c388500b8db636f27a9c72b071635b21adcdb31ea60d6c6cc8065013640163cf885b0fde4012804c259200f0bec6db500580ca086c6db86751f7d400e6db869f05f61b5a29fc421007610ec29285270a7e36e41ab8d42a0030be468d4fff8af235b27fdc21b1ff3096c7fbc6751b6d0d6e7fb8db10cfe088c1ad8da51e120a946b6827100c60dac1c1809b1b761e5c2b2889b0f7206640a987578386350a1adc22306b61d5c7684f658f8a1f427a2c2cb07b51d5e7fb8db10cfe10ac39a873b1b7636e432a86ed0c761b4616586a789961aa22a7cf45103914fe01d843b0a4a148c6dc86551ec90d6e1b58ff71b62088c33f842b0e6a1cec6de8dbb1b720e2c1c383890caa1bb46b6863b00c6026c3cc87a10f2e227440b889b103a222c3dc86d10c3a0d6c0cc855f1ff611cc01d8ff886b71bb45f5815102a6350c2a7853f0aea172c35383db06b61d5c389453f8dda10ac26585cb0a7e1482368c69d0da1153e2a78ffd8eaa1c42368c6d11b6d3fee33f842b0abe162c239843b1ff3)) (q (ReplayFast.packedGroup 6 0x157603f90328a7f158c13a842300be12ce04e853f0f4107ae13a8d6d1942369402f8fe701321e7c42d87ef08b6366403f8d1b027207140f5445b86da3fca0f5c05f1ada108c13a8ca11fce02643d0881710623e7c6dd879f10b61fbc3cc889d0f6620746d28025004e350c0a981eb02d6148c22d827500be157c2d78207042226e40c989f71fe609946cc41eb8cfa3f9c2118339068236e432a86ed1fde1c4c31d86b11fc1004e6d98013194207ac0e581b50cfe12ac6b684b31b62157434d8655119515766b6867f085612ac23981c1054e36640378da504ea157c6a18ff71f1112ce6d2867f085612ac239855f1e0636ec0e48d43062a0c867cb89c6862b09d41538d9900de19e47c441eb802632846d98315039606d46d28dad064202dc6b6855d096636c42b18071096236ac21181eb1f5515761b5836d0ab907ae7ef81ea86430c847da48cb9b4a206e39d8db88643369409883210172012c6a1804f1b56007c0388423039a36c42b1881b1b3219ec13f8f8890371a04138869b06d618f40f5432180e2206a18ac013194236cc18a83208e47088c761469d816227da18ac3150d3a06ec6d2469d8cfe10ac2558473062a15e46dd8f8f1f190c560e58da51ada19fc21584ab08e63e446cc836d00de0c5413a80b1119627dc1c98f030e4636c439d8db90caa18ec7fd869d1f5f1fc46db88170cea0bec7e24f919b4a19fc25582a70d3619546dc89c71dfb1cec6d849c79b723694781872f1b7515766cc82231df915662ac85bf0ab90c866d980131942072c190482b8cfa1f92411c1bb1ad91ebe16b8db48f5719ec039821b084602f417c8f950f161e1c3c0881710b6227441887ef0f56117c12e8193022510e6214845486df3f1c22f43219b5a0c8431e843906de12c48094549822a3e44415436f9b4a1a6c340867d1b3236ec1b787af062910e67d78fb486433ed46d28dad0846062c0388faf0642366433d836d062a12cc6d8856308be20bc42d87ef04fe3fca18acda5062a02e44e389f700960e844f589ff06560fac1af43159b3236940a58d1b04fe0be45538a9d1ede103c18a43219b5a3ebc038854919de108c11186810c3209c46d5836b064212cc7db8db0864318646d580410d02088c13782f508461a6c3298db509ba10e4411885b0ffa0b5c1904faf80e2369440dc42304ea0a9c6cc821b0cf60db440d825a8a9336946d685491f5e09fc6cc4faf9f6a36b42a48faf096636c43408275044609c41b586191b56108c0388fb78ac607ac7d54faf84ea01240a680b88a9336942a48faf1f6b06d46b64f3f9e7e1f9a3d7c1bd0f5e36c46dd873b0cfa3e5c6dc4faf9b3219ec0398da508460db47f9881b8fe2205c418845f0ac63f522a4c223054e1a0413885491ada0e2c6dd87af837a3e3230cc681054e185e2588fae8a9301c434082a7044609c41b580490846053405c81cd038212c46d88d431b56158c0f5c0450a4e054c21d81991036023644d87b8802736cc009854903d6023430c82750c2d186680c86190c261aec6cc80652022026235dc2a50c2f408480945499b4a0a5c7fa808d03d62fac2a4806500c2366468d8223018613e43d790128a9302340f585491ada40643098615026202643d08817111604e468d81fd1ed20bd436a8db68a9302340f585491b62406403180990f321e7c44e885b103a1ecc3f786771b32185c35cc7351b7519de30c86130c8f0db412d46178272346c0f590190cfe10ac046863d0c2e04c45f582231fc636ac324864d1b6a36e4376863b0c8e350c2938153086e05a40b584d103c20ce408386b90e25191e09c8d1b026201440f48fa50d763dd22a4d0190cfe10ac31e84a71e063e3c239869b1b7635b42af827500c60dc404c879711361ee480581991b6a1cbc0a986491b72350c6d585491fad0dfe2e2857a861310a402a902e83d736b40f5827500ce0a5c1408da51b32088c3408271070619dc6dd41eb9b5a023431e808b17d604e409f8d1b19de3ef43238da5205a36641118681054a09bc138869b06120c1c1bf84b703d60f6a323c08d1b5a04e468d813f19de3ef46d8863d01162fac39a8dbb0cfa3ed46cc82230c8e09bc138869b060e3d4c25b81eb83d601547db46478d0236c4033863d17d61a647e58dab0076193432380989f7b019c3098fe71f79407626284fe9ea3086c7a85019a0723e8a7ffc36f06da3ffc6dd5015836e35b2046c08d1feb04fc6774fc18d3e1aba04dc0d102cd023604d808d20313e2e0a98198811b1a04111809b04ea09c41b5808d052e04e46d28d1b1e120e0c0618d6d1b7619dc6d6842b039e36c480a85651036226c3dc819902a2054c81180308cef1a04111827504de36dc33882f5201619dc6da882f0d3e407204dc09b1b763f046d6867f1f1601940318d991ada3c247c78da51f1b1cd46d84e8b80a23a2a7c5c09b1b763fd46cc8f8d1f4640ec6b68f8b0cf2086c12d836f036e36927c6d0331f8236b481c809b1b763fd46cc8679043604c481e8d6d03fa3da417a8f8c9f1f19fc2158f8ea07b40e481dc67904360dcc7c5825a9feb3f046d6813f19de3fd481cc42b17d600cc01d80371b56350c32b84a3204b114c22a84e909ca14f27facff520653e3e2538f8e9feb3f046d6813f19de088c5f580c309f21ebc6d580991f8236b43cc8ff5113a40946d847af8856) (ReplayFast.packedGroup 6 0x6ea139cca101c209cc0428081064236cc3298db51b4a35b40088d9906da346c14280651b6e086c33a83030d3e22fc12d432181c200446d9867f002611d408b4273802236946508db301c2004c1398db90e5e36ec7818db1092636ac158902084e7038400984751b6619fc0088655022f0ac434d401181c2004c23a8db30cfe021c6d28011054e1a6c32a8db91dfa36cc009847501c219fc19040119b4a32840088ca11b621ae46d880e1085636cc00984931b5611d45f5867f010e11cc2ba881b0cae088c7fe8fad0d461acc2e5854b1e1500466d980e1010e36947818dbb002219540f54011802611d46d980e10cfe369414b80871f1e35b40318f031b760dc480c842b08e6157c08b8d1b0272024c3cb889b0f521ee40cc8011022a0bf46db4117802611d46d980e10cfe36940438f8f1e0636ec21584730ade2fac27c85cb03d6088c08b8f0d04e5045e2a18dbd0eaa3e4c209839081c3045c02f8dad084636cc0708ca100ee01e403a8d6d1b32346c10d867b0c2e19f46db8dbb0606159c1b987ae8c2f004c6d980e119421d5c1578dad0c2e36ac23c81d11b611d5e6d6811701c2328403c8d990cf601dc6b6805f084636cc6d2827f08b61fc440b88310eae19f44084757822e017c6d680e1194201dc6b680791b32369413f845b0fe2205c44580751a360be433d80a1002611d46d9869b0ca636d47f48db686831b6c3ab40e19b5a004c2438db1039e03820dec89d10ed03866d280131b5a121c6d8811700be06f4041807f1ada0d040708dba8f5f232c12e41bb898a172a08bcdad0846004c6d98117039e36c424384790f5e32846d58d99055e185c039867b0cfa06ec0e38dbb1ada350c2b0815306e606643df8887105a11824e3c1151373226c3d448d185ae192426e8fc08f033cfc18f41179b5a1e0408b48cb8fe2205c4188460822f004c6d88da5022e36642438ca11f6a09fc33d80730ac63e247d547818f0236b245fc6d50fe2205c445479d8cae1e720e4c1c91a8520466dd856708c11e0608b8781037b36646d28073002611d46d9808b08fa0ac46d586570d3619f46dd834106b5045e3d78db1022e019c0388ca1037a35b23d7c0131b66121c23c8ca10c3236aa08bc1b9022e36cc34082231b4a35b43d78dbb06823284153826f04e2103c1c883d506211ebe6b6811701c21e060e68ca081c3346c6d9868104463694211801308ea022c23e8fe7052e04e46d580930852195c3cc889d0f021e943d988cb08aa3c2c7eb805509a2350c677814f02a602f47ca80e301c2234416b81651b6a22fc3598fad06c9045e0dc81168f3b151c7eb454f915a20441e241179b661a046d2801308ea35b408b8dbb068232841538f9703d514fe30f8015802a06621a0c3710ace004c23a8db308fa3f9c14b8dab0852195c1a084551fae01546a18cef02a604fc0cc8093070f1efc443879c868315140f5c72f1b71045e6d9868104463694009847503d60a9c30c869b04de09c47cb8dab0ca60c1c1c38db91b6a045c02580491a860d9467782ed0a7e0d0426e82d715962b342f484f6822f36cc3298db51b72189c6d2801308ea2fac05c8147022e072467782ed0062350c1b282d702b614fc1a08519159907ae6b68db30d02088c6d2801308ea328423e8fe7052e36ac21486570d3607ac04987990f3e1e5c44e885b11361ecc3fe87b9119611547eb801b00aa33bc2a7836b04e60bd480587af063d153e6b68d4302a636946d98681002611d40cc81950abe07cc2d7854f1b720d94108834113ce097c09748cb8a46151c2a28d431b72054c7dd41eb97d604fc7e58cee8027004c0f580811a3601ec65080871b32017c1408139013a1e7c42d87ef1fee15721b7c21b02720be404e89f304a907ae0098db303d6072c1b7482182a61ed6293804502d50dbe6d9836f00251d5e6db869f1b69157610d82811fc90dbe0f581b706de36640f5805f1ada073c6508dad0cf6108c6d8856308be209c44d87970386350c01b8281013114fe32b8655204e36aa1b7c1eb00be020c03f8d1b194236b409c8d6d1942073c6d885630eae00dc1b741eb9b5a07ac03c807700be366433d8da51ada108c0e68db10ac6117c417885b0fde09fc22d436f86de0252259c6131e950dbe3d0881710623ee20f5cca11b5a017c0f580831b3206bc6d282851a8600dc81441eb994236946d6805f1ada07ac259853f1b62158c1b7855d1b310dbe211836e8abb1574650453f9b4a017c7f384ad0b4a16ac6d588cb1fce3694211805f0d0207146a181530a7e36ec2b383711f4d14fe6a18da51372153c4108db9110e0d0429687b4896736b40f58d6d1b4a017c29f8dad194236c42b18297084612ca29fc05f1b4a32846b6853f1b321a042118fe7095a16942d580951b561e643d0889d102e20744188f9f1b7607144dccd430a9e36e4326852d0875153e32a86ed0e2e1c44395832b07ee0d7a0f5cd6d194236946d6842300be07ac2a789b91b62158c2ae8d9906df0a141b749b99b4a017c7f3855d11973664142809913e6116a2a7cd6d00be14fc6cc8681119636c434d86570caa36ac2a78db89197017c6b6853f1b321a042118fe71f2e02546dc8799113a207434d863d0cae36ac7f6843a8a7f0a1433d8f4883d735b46508da50846017c13a81eb1b62158c29f855d1b320dbe33d836f08b5))) (q (q (ReplayFast.packedGroup 6 0xe0c3f2453f8a76172a181c21b0606096221dc4210875096e10d825a8a57086c337864689d30fdc1ed445d8266025a08ac08304460e2c7b040c18cb64032008c66d1e95003665080c1001a14ac22e80050536157c0088dad0d72366408a849d20620014337821b0536404222ec52b1942030400680050d160ad480a8005093a0a6c03184e9013a0d6c04c845d1a8513a62af80111b5a021c002829b093a1e8440b84e91da20bd44458873000a36dc33486d30c2a1a3a274c53f00091176274803b1b550c86031835b070e3e2a008c005093a108c33680670022117a006cca101821174295832100191bae11187ac801b0454002849d05361ae46cc866f0dd61fc43f38817113621cc00646eb800a19bc10d829b20111ae600282231d8614fe1c1853e864314ac22e842b000a328406085850d160ad4043868708e612fc190901486b700dc04c4321810e088c002849d00c61ae46a1832106b51ae60318005093a0a6c01b809906431e8440b83210a7f1cc46dd432191160c82295c00501821cf46d24455824a00c21adc0590856001414d809d013204e47d18d1b018600c40ac845481c3086c7df40c19b62073c002845d1b6236943aa8ca1000a030424a8dab08ea11746d88da50856001407084730d061cba070c0051fa21ce46dc40c1994236c4070845d0eae350c0608fd2822b01943d782231b3103066d880050eaa36c41ad80050e5e00dc002829b00c602643cb889b0f721ea43d0881710e61e6444e881d02a611646d88bed17d21c6c34186b90dd6366468d82231d8614fc043826f02720dac25082f5033206546d585fb0842190c21d81150a2614ac06085690b7a212c44a88548d730014337829b0f421e7c40b885b10e61fbc37586b88f5f01940318d991ada1eb61c08ec28abb19bc2ae4757838a36c23aac5710e5f1ccc6dd46eb810210ac0028473094236ac6db86bb8c8619a434746b98aba346a298c5311fd6210222ec45d1b59187e37686612035159e342900e88bb32840338005091219b4211801108b914fe11180050d162fac48b87390e6636e46dd8dbd0dda1a1437087750cb616bc31d85390a861a8c2e544e980b210a41118beb027204fc68d8cef00fe030c81a445597d604fc6778fdb1f490c86111800507063d8417a8db70cd21b62139c7a11eda1a3a070c0050d1600560e782ba80273db43d04011800a1224336829b105e209c42d889b10e200363cb8099013a40ac6da863f0d1d001600880051942208c00984750022001465080e100f636cc15781c71a8609cc6d88153001a01bc33f869b0ca636d48108dab085611cc2af801503320dac80186e311021ddc44e83b50f660ce4410401581c236cc33f801308ea00146508011055e003434d86531b6a1efc4438885200500160068281001a019410d8db301c219fc215801308ea00146b68085062a11cc80c8f8f1b7615dc6d88679092636ac29f84e904e20962002c00506d600340328db301c219fc215801308ea2fac1b98dbb002a36c42498dab0cae159c00c808108aa114c68d85e902720be430f900508561cac3f286f10642155a30fc4e509c633bc7d18db50c33024c16b86178f3e0c7c42d87fc8acf36cc0708013000a00341b98dbb002a36c42498dab00ca086c33f842b08ea11cc80c85750a7e13a4049879f10b61fbc7fb825889d336cc32b80e10856004c23a8beb09d114fe803800c802b0034032821b1b66038478180811a3600546db82f90cea096229ec0851f1d09c63f3889b0f2e024a002c0131b66001432b8dab092609cc6d84005801a019410d8db301c219fc215801308ea2fac1388dbb0cf2096c3f3889b0f2e09cc6d884931b5600146b6808508e640642bb809309d304e409f8d1b19de13e402a85cb09d2114a002c013092636ac006821b00ca19e412d87ed110e1efc3f3889b0f2e0384215847517d615940cc800502a6024c6a1813f00b2409467743418a9a14f2139c1cf002109c600984751b66038433f800d00ca086c18a8d6d068236c42498dab04e2020468d82f904aa1f9c3f587ed1136223c44387970f5a1efc1394271802611d40708db30cfe0c546b6800d043609c43df88870fda3fe21a0c00d00ca086c0708db31e060054040900104a90c5621580850af211ca139c013092636ac006806501c209c40408d1b02720be480f809284e336cc070867f0856004c23a8beb08e6157c2ba819906423f2200ac7e711361e5c00680651b6603847818fe70102346c09c8092801b36641398ca1002236cc070867f002611d41528f971b72021c1118271070636ec375836b04de0bd421584730abe3c246b686190d361aec6d58653084236dc6da86710d3e1b544408883113a223c43587bd0c3e003400a427381c2021c6d9867f00223c246b68063002611d41528f971b72088c13883831b761bac1b5826f05ea10ac239855f20421a6c35d8dab0ca610846db8db50ce21a7c36a888111062274447886b0f7a14fa0f5c06f1f1107262f48556802307246d28db1103607246d88da50d7236cc32a8dbd002236640708db30cfe004c23a842b04e601ec23985791ada01bc34d82751b4a3ffc7fd83411f5d07266d980e104e601ec7818dbb1b4a07ac6d980e104e601ec7c78d6d1e0636ec33f801308ea10ac239855f1b4a3e5c18a81c88643016422a84530a9a) (ReplayFast.packedGroup 6 0x5447248031142625823d5c56308fe117a3c3c25505f63a0234ecd931cf21e1c69d89cd1f521eac3f082a9053e0ab47138df7072639f434e84971cd91f863d58fa904ea033c6e382ed007e0b4c4ea8a131c923d8402781c10732371c6b48153067a274411683650fc2198476484390a4605aa7d4c075019e02e4027804d1c92371c17682d314262a5c1458f609427122c73649cd939a397425586e0939b39e46c980b70f5611642b18581139a284c45c8e7c9427033c2588e491cda13c426c8a1291730a641478e271b8e3c3c39b8e828f57050c73647878f0e364c73c81c11ad2054c01e81c11ad23d8405180b7015a11d409a80bd00d231bc45c8dc70e7a39f42558fa71cba1eac6fb4fa78d0219647d2c1ef04de09243de82469d43199412447879f1e072c01e8d9302a604d405e80691cf2389c45c8dc7009a1e1c05c807b00f239746fb827f1d411e1e7138d9304ea0a7c1568df7072639f41b6866f0f0d22e601e80cf0452086414582d3067a0bb445c8f339e6608b27cfc665048d3e5602682429f231e747244f8f838235a27c6cec90fc13e2602784b101713a8633d81cb036a07047138d931d4235a276fc1b51b2514ae3378f8d1f12051c05c8ca110de21b476288691dbe39742548e790d7235a40e381b11c4e14ac6c94f8d80923e266b68d129eef39e40e58f6d8e7a389a677c66f19dd3d860e58e269e9b19bc1448258901311d424d88951cf913de404837886b70194144835a89e313c42e084f6915b19ec03982fb115910de02284369e931a1c08f826e9e871b1c3704d6d9ada2fb27a0c51f0de6056a0cac153032920f6204841e8967010426c84b29077180c2a4c78510bd12ce287883d10763b1479684b280db01b448b82fd0a913c9e342826e9e430ccc7ab4f1d859618ea78ac5c509fd3c2e2e484fc9e13154422b4f07833a00c277ecbed09b2207a22dc27f08b53bee26b8f28903f207c28744378a4e10da779c4c509d93bc620983da9dd7073425a452b80de14aa770c8130f85350e2f0855499df350c6774edf9e5a2212768c17302b52fb60208bec8c9b193421d4ecf90d2096a2a3c54708713b0e17c82589d63013c32b84529d5f19f434d4525808a1492750c56303d53a5641683691f153a3e27f84c5018e040a6dec5271a3536ee1538079017136e611180309147228c6d382831b2d36de3098f2e954f15542e284ee903f20fc40f469d86da0a1c34e8aa69b6b19ec13f81ea9b6719743d64db18aa23a326d6c07b112936ae26480cc9b4b2f9c2e547878436230c12d87870fdd366626c8f2e896712cc7974d6d9d6232826a1cf411941346e6508643008a21bc762843a99df01ac17c866f04b13286321868e97db136479448ad915a22125f5c65d08a52fa637a863a959b171427e49f7899a00c2456c8310f660962451c29904fe367244ecec9002d226e3438472912b19fc239488f82221e0a446c5c109f9219e2ea8f148f5704d43d547bf894a1efa1b7c28106dd065e0388196850b0a147a4479f8cde1e7a3d7c63f0f5d21961118ee08abb01842ae467780de19da42dc4291f592166039903690af108c7cf445b80e6116a42ac2191e0d214e3a38f1c90a31dd476741e383aa078a0fac1d703e907ee0eb81fa8ea31d1c3a84233843208ca116c219045908c610c823083cb07540f241e783aa079a21bc421086d10f6210843c83f3075c0fc41f783ae07da12ec21b04b9095610d825488bf108c22f42598436096212bc21b04ad20663a38eae8e9b1d1c3a64461884611823a7c7470e9d1ae624886b8901f206440747d990321f623e6c8190f991ffe43387fe908b219c432481790ce21123c5c8170f151e8640b87a08f0f216c3c3482f90b620ba3e0c85b0f8120e64468838906722344194803912a200a3c2c8a30f090f1645183c4906f228c41b4813915a204a403c8ad100d20fe447883e8f4b22743d244c39136130a3bec89b0ef916f642c85bc906b21542de481390a216f23ffc8570b791e1642985bc898720d426143c590260f12194c7ff0651005e3c280168efb1df400b47878f0e005a3c5c78b002d245e0368fcc919701cc7f9488b890e3f62443c2211eed08be325822e910b01cc7a6488383b63c82440c2931e4d21de2148ef290e710a4778486b88523c2a425c07f1df5056e0ee815a859f0894167426f844609ba136c22304d907c60ec81f084970884125424984420922122c2210489091e110824684d7088c13544518852114222bc42908ad11ce2158472866f089c19b4521885e1482121c221048507fe0ed81fe90830fa474744538852114a227c429089d0e2e041838a862b1a0c18a482781063fc2411c0871da120862148eea903b17bc750481b87aa0f441c748118a2a15ea3f8c19b0061185630a86d4870b0a8c37542f3870a1f92176c2ed07960bca3f3c5c109fd1efe027842b0cc23cdc229854b0a7606ea35cc0450d711e7e141879e872b12a4215857107290c2632e83088f7b103c74a47b980f20a8c2b347b3902e1fc23d7c2990d1d14ae143852a8f5b1314279479f84360bec7a14005800a072c00640058f3e00146d2873d1b610e2e111838b1dbd1ea67e1868e8f3f073400647578b8a160a3aac4c509f5159e11185668e5f228c42046d38cc240343a985231ee20ce40b546b98842190c7d446478d0a)) (q (ReplayFast.packedGroup 6 0x912453c8a7107213827ddc05704853ce603284870cf6026479c845e8a5719442954fb78cb201341234dad895636b27dac0450fba02727d3c145013913a638b8711065613a27d2c52b027e3d1a7c8c039027e3d1c72e4f4b8cde1936322868e8a5b14b43264e8b8f2e21a42ae4e838f420272447c0370926071a0cbc053048d06563cb808d10d21e6410d819706da054c30e8255111e0652740c33d045933763328cdc9cfb0a34327834301261f7411846d780ae1b5a73cc66500b63e92736c26f0f7a07ba2a3c4a10a8d3976322852a9c93199402d84569c4f1fec18f4df7859e0f6a6e3c6330c461c5a34ec6450cd21a74295445d806a018422e4db180ca03826c9c29d0dd535a609f809c9a2715cc250889a99bb016c21c49cd806a19a40a0827384e6025a2b7c56f0b95258673e823090131344797400180021b823d4c68f0a8321c47cd809c80db19a43d440038ca2071a000c06d19ba00040a28e6c8003000472e89cd1d02000472e8961000622b46fb40038a82392474080011cba19cc0368cdd00062584637807f1012371c01c8f3a9013016c7d3454d80b236c22a0ce8100023974339806d19ba258401d8f3a8003000c4b0806d19ba31bc0408e6d0a82000403180651b2637dc29e8e79093202743cc879b1f223b1475d883f1c9215346e38fa700a63d2c689454d9cda01b466e853d1cf21264111808108563e3c7138d131ad2030c74545419d02000c73680810cfe25840368cdd18de15346b4803701261e5c3cd8869011a1fec0708df71d0611d44048499091e157c73c8e490a7a15bc32b8d931f5a054c0cc854106d610e476e805500b60bd46898dc71f530b4c18f4e839d0225840368cdd0a9a35a401b80930f2e21a40708df70f3620fc3cc8ebb1d8a000c736808118de3e447248f4b1a26389c6e380531f4d389e0368cdd006e19fc3288231038e01141a18e791c4e3a0c25382a51f2d3e463cd883f0f323aec736808118de195c251889509f2143c268886b10423b7c77a8dc700aa152c6898e830c9e14aa2a6c0031cda02040368cdd18de3e447d48033007200ec01a8dc71c92344c32c84a30872208444a854d09ca3bd27c8c06d19ba12642478f911cf13ea674080031cda0204215896100da337404b87990f2e1e6c76288690ff620fc0708df704463ed468980c300a23ea401881571b253ed67da805700b2371c7c78e489f6b3ed42874fa785423e9a7dac4d109b239247d7c6571dbd3ea60c58e8112c203846fb8223000639b4040867f0856030c0288fa91dba09bc01882a106620a940f48391078e0f44175850f09a204227d6c4f90b95038633a80e09f530144001896105ea0c7c16881e902923dd269dc50f138f20fc3cd4003800634ea36bc2ab0cb20d4c124400380da337409c89611d021b5c001803b006e39246b4879d1cf2271c3cb809d093239b24e3c06d19ba04e417e8061138d1b6619f8fa88daf3a044b082fd00da337409c80611f5a1e5c43f861b8dae186c36c4fad80da024c66e4fab8ca23cba7d4c64f04613e3e3288d989f1b19cc01a81411e753dde0bf83629ec3131c3544ec986560e4273ecf8d02d5284e33f84a31f2d25860368cdd12c23b2473e8f771ec2344c0298a129eef11d413a806d19ba0a041468df71b8e1a047b6c6590d353d867648e7d006601b466e8281052e0a3409f8df71c4e371c413805b1b26392403180950f3620fc7368f4b80da337409f8f3389b2143a787c67f094e1a6a76fc4a308a53b26036829b19b936ee343826e920b19cc0338035028224147a5496180da33744b08a13851a371a4e6c06d19ba120c736496180da33744e68e2712c20a046fb49cd80da0a5c66e49619d0239b413a806d19ba31bc0a2829b1cfa19647d3824900be021c03f83531cba34ec6b48483006e245c482cf3901291e1e26c84f1153114ae01f82d31e550116022833d0461065e037836d04b501b60e68787032e01b42958dc711731964255867f0d351f860bf8e888553067c0ad41978a56371c1568e7d1cf20aa47b6406d9cba39e4036847f1cd901b60cb87e11cba065c098814d1a2602f40368e808fdb196412347e1829634ea3c3cf771cf91a7675d886f0d1d14ae0cb814b1dbe065c0a68d3b00d2086411481971a260bb401f82d3017a07046b481530162072c713828b067a241479945258bd21eb2183c8250f1a08c20e3c5270875065e0da8d930d3a344c02481971a7601a40e38e5d00f63ddc73e84ab1b76225405c8df70abe09d415782f91c4e0db412a87ed06d23e2c7c741c7832e116428041978d3a344c0248d931cf201d43c380b908ea0c1c6fb806f0a5639742b1867b08be20a44188ec50f66116c71381c71ad2054c0cb81f31ed20bd412c82771172371c73e8f0f09623a0c2928e488a5711d403a84a50956392473e8e6d050614aa183c0750d3a344c02487870186088c1838e5d08561a1c391803104de103c19881cb07210c1e03a87871d021a746898049017211d40618d931cf231bc03885630ce6117c4148ec50fc239f42588fa70d0239246e3826f0ca2011c797830709a204147ad83f905d51f8634586e08f0f02dc73c869d1a263d8403a804904ea030c6c98c6f07321cf439d8e7d1d060a9c6fb839300de0db43c387ed0fde0da44178e810cea39b43d58e5d085622542af81990f7e) (ReplayFast.packedGroup 6 0x13c13a88bf17ca137456382fb139a2f8245fc275009e0a3c13b88bf09ba30c43d78c02917f2b1c18d80a513ad1e9e5de85c90b862e7c5fb8f3f0f4e2dfc02784f5186a137454c828f04ee22fa3d3cb9f00660a3411787df0fc61e9c7cd8b9f027e3e745cf4f3f8c962e7c0198275045e1f7c3f187a71f363ba479f804f16fe04fc7cecc5309b6038c00480929e7f2e7c0198c3509ba3cbc49080ab16fd24862478c5280db22ec1e683d905de17240ee85c303be3bdc02684f500da30d45cf8b7f09ba0b5c09f89d7041e2b5245fcc1118ca1ebe340826e80db170c2e481df03ba3bdc27a88bb009a00cc1e683d905de1a7c3d7892117262d8c32488bf171e09bc3438681172a2e6c23e8067053601b245fc281117d248616b892109ba19244688ac710f60bec7748f2f139a2db42478c06939b09bc34086e092430b5c5b888df180609bc3438681184e30c403384890c7e0a6c4e68c2891bf0bec1408a928f5f015c02681df03ba3bdc01982750472237c16b892116e204fc3d78c031df70bec33a806512930c7c79f82588f5f09d40ef81dd1dee0a741508c17186219a44a287af0027004c6b44945893630a2490c2d703b2137432488d1158e28f4565887b05f63ba4797843d02ca2f045b382a1092a2f2246fc2750d3e01340ef81dd1dee00cc5c98b63117e2e3c14e82a117222e6c24a86690f5e2e5c4378ec51df522fe17d867500ca22fc12c48bb879a0f6417785c903ba0f4c2e181df117608841148ef70c4e00c427a842b1242237c16b8f9d173e2e4c5ca8b8f21020c3417d8b9b055a1a645b1847d1289237e21585c30b9213d41ec81d907a62e746358c33188e41fc1868c0f05f6252406f88dea0ff19cc0208275053e0a845be8c63027e11f46dcc0671263025c0098ca092430f341ec82ef1176077c0ee85c30b923bdc27a893112420f341ec82ef0b8617240ef81dd11763bdc27a8931044200c411483d31f3a0c346dc907e91770f341ec82ef03ba0f4c0ef9087177a24c445d830d044600c42149085085224865ce8c33120f136462848bb977a24c40ee81df03b6248483f8db918d62fd417d82fd007e303c5dd8223025e00c4098862f117609bc6318275120d36e649089310b9207740ef84db18a613ec17d842b1b72301a845c031211310ac281507f924207740ef8b9d173e0bec5c78223006210a48424bbd977a41fc5ce50878b92170c2794bbd85a60b5c5fa4935926a0bf417c8c10926b17242e185c7175a0bec5de462783ba077c12382210c4e00c2498c1dd03be24c449a8030a10b421426d84d7172542165cb84dd1851420e8418277051a2db2841cbe105022daa7d2c4a509460ad2497c66d1e75241e2148c330ca20b4c020842b188e241c1538b7d08fa3e9245dc8bb0856311c2148c3308f60a3c42a892f120e1f8c05a8f9b16fa019c04b4fa580ce3e927cec627085610a47ce82d7126a137426d8c289f3b2e4c5ca8b8d0c92091c13a829f05422d8c5cd803b092a019c3368f9d0d1d42065cf8b9d0c7e0f341ec82ef03ba0f4c0ef8b8f061a0bec49082d5171a088477b8031172610ac5ca807308f61e7a490c1dd03be248448f8030a0ff0b545c64f238bd60fdc791507d86aa091283dc0df03c941e612f83ab057141de0bf83b103a541d635986bf0c7510be217842b0af941ce32e865b0aa541c622184bea0df14542ce855486270d74189506d85920c42835c429085a13b2834c6bd0d6218ea833c7050e1618ea832c62d0c421c5a831c25f1ede41861ea830ca0bf175482a453f87fa17cc36184c50ec214fc2764ec18baa41547608602a0bb3b04302454d8cc2153421c80fb81f607c282dc5c50afd41660fd8ed99db2180a82bc59f20811d5e3ab8502a0ab0f9406b81e4a0a7097c1875051823611bc280504f8d9e1b82826c3fd0eb9404e2f99012a0973e4c1af504982ee0d92189c66304950c3e18983d1061d411e08f8310a08b020423948538ba23f5442950438eea3e0a816c729205941060bc85549037097c40d830ca07f1f5c7e2426d8d0a09b281ec5d3103140ee28e815aa073012c05c503787e21d7a81ac5bf0afd40ce03f826aa0631c8c280502f862a226c1c7502d83520e42066c4cd019940ae32f82469fbf05747ef50298ade140a1abc3570e25409e4498840a04b197c1225023864e0e741a3501f8ae211ca80dc3150a0140662e785930bfd4056331865f0ec1404e1fe875ea023176c429500f823e13fa806c4cd02320332805c7210e4e402636086b50c75401e1f187010e99400e209876a9fcf0fec7f34ffb81de3fea7ffc2c3023e3ffa800c2c31fff105c1884ffd846a0d7a7fdc0e500613fe611a82b09fef197421c4ff584ca0e327f9c5c509e53a5e2c285a30b522cfc59e85fb03261c7474b4ead864e0f8c756874c9fe3202c3e94fe78bca3f9a7f7c66108a53fb641185009fd7105c186807f06213fa628c815a908f1f344234fe78ef23f5a7f2c17706c53f8e11a83609fc314542be4fdf8dee0d8a1bbc24f06ed3f6603f80309faf1b143af4fd5915221142ff4fd38dde1c5a7e6c0cf0d560bba756cead06913f2e2da852e9f930f541754fc78bae1bec3a64fc58df621027e1c8430a5d390e21985891c8514e629c85ca9f830c9c2a7433b86760b6a7dfcfbf09bd079e0b281e69f7f20e43e44fbd8cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x11260a184d913ad0e166238c5109b211dc56f406d801222ec0058b7d009a2fd41e683d905de06f46198b9d00da2ef462880ab0f0d01b62e3827705160a3c6078c1f18c60e143dc8dad03a215fa005c009079a0f6417788bb037a30cc5ce8033003e00842568bf500ae002c631829b092a31ac3348d6d18a1002e61984ad17ea01b4224800a80db19642e483d904ea0a0414b8c0f183e1a0403686a90c75002e61984ad17ea2f2c09f86490f321e5c7628eed10d2002c3388c4709663142338c6590cfe19c42538f030d36000415082ab181e3d4460f4671979630cc62d8907086d002e32c800b00ce01940318c47181e2f74150853d048a316c19c87b48c9304fc3248667012e316c5ee80670a7a311a256c28d0a561f8c7cd8d690893123c62841bd973a00cc02d804f00b22ef45fa8b7d17960a3409f8449095a192462d866717ba06f46318d69012612240328c471a26303a0dec0330cce2f7429e81bd188d199e03180928c9335a424c8c50895b2e7414687990f2e3aec4348f2d1e56397474086130c7a193c6318c1f18da192462d84ad188e284c1528c0f00ca038463546498b92170c2a284f3089d12b6033848711162a5c22f8c6f0756157c4154449809e2df409f805b17ea0a340198449088e19243cc87971d763cb4795822d1cba193c19c8c6318da128c2568c4718b6222c38b86ed18dd192623a809c84e70a34119ce5d0fc63e6c6b441bd80ce024a036c3d70b8e159c13940099176007c01083cd07b20bbc2e483d30b860f5c2e38e8700da0c340048275037a0a3414d82970cce08cc5fb8c650c923082333c3d70b8e2e345cd8b910c93196434085670c9108ce2e185c91176171c74383d907a601b4186800904ea06f4146829b052e08cc27a8311079a0bbc09f908505ae047c4eb46498c7609ce83e86f48467007c01083d70b8e016c5c68bf117c61a0432b85670c761bd47cb8a1308ea2f9c4828004837b002413a83d907a601b418685c30b92171c74388bb003e00841eb81bd046610c4374828f05162dec5b786810cae159c31d86f5142613ea119c1bd16c60b5c1e683d905de0f4c03683110b92170c27a8b7109ba047c45f89d6837b0f641e9806d0622052c45d804d177a170c2e4804f09ea0f341ec82ef07a601b41868009037a07642e382330dd22e4c147828b1862305c3dc882703a230e45eb8c2d0afe15945208ae301b2276a119c3d907a601b445d804d177a170c2e4804f09ea012c004830d05ea00cc1e682ef04662e3426e89d702860012119c27505164214324869f03b228f4357887510f621f443f8ee90f1a1b5421e82330cce19c40b281ef17860e0c5e741bd96fe1ebc14581cb184100261ec806d05ea22ec01983cd05de00240de82730dd20b543258f2b0fbe21e43d28b7f009e30d23d2c6e90c960b5434f86af117e013c8424273879a0f6417782f5037a17242e1843109ea09cc3d288bf96c61ff60a18b748f4b170c2e4843109ea01345de87a517191ebe5bf804d17ed09ce324803305aa3cac3ef887904e62e7c5bf87a589ba02ac54c42738c9210c434f8f3e837b00cc13981bd16c6013c0268b93177a2e34324831f1e5608be75d87f8837b0b5c18f87f9037a3aec468822f0dd31ba402d804f16d51ba65b8804d17c909ce2e485c3173e2dfc16b804f09ea30d426e8a99014e275a004c06d05ea22ec0198009177a09cc3258f2b0fbe1fec30c831e801301b445d80090c33051409f8b968013077c0ee8ef705ea00cc00486e90c321e92374c1df03ba3bdc37480968013077c0ee8ef700120274374c7990f363b143fd831f05ae2e4c32490851e5d002600486e90f491e9e4908c348f4b2e4c2478b968dd30b5c18f87f90f4a4214071427380662ef45c6813f063e1fe43fe87a51f36024c00480e309b60012036c8bb079a0f64177806d177a1e9c3d786e9117e2dac09f88df04e63bec5f0427380da1ebc45f88df0dd22dac09f88bb177a00cc1398edd124a1e6c3fd8324939b17e482c49259ad204fc01985c90b86171c23a809300ce018c6d28bd30352226a139c6670d0e1a045f38bf100ce18fc244827291bf2dac13a9083053609bc3408bf0917f1ebc03688bf04ea420c146828f04de1a045bd48bf8c961ba43d783cd07b20bbc45d806d0f4e1a7c5de822f0fbe21e435784db16ea1ba41e683d905de22ec03687a70d3e2ef4325822f0fbe21e435784db0ff61f8c09f831f05f6301c842813f117600cc2e484fb104622fc23a84a30d3a313a45fcf9b113606a43bfc09300c62f62374c7af079a0f6417788bb00da1e9c5de85c30b92171c7438033171a2d8c325828d1e561f6c43488bf0dd236c45c746e98d3e2e343258033051a3cac3ef88790d5e3aec43787db011a237c5cd8681054a3b748428b91171a086400f8021079a0f5c02c865717120d7c31d833d0dd224943bf86710e422e8a46fc6690d1e11d424a8489093a2e4c5ca8b9900b2344c44d882317122e2c2af836b00c63e2a45fc3cd07b20bbc46f89cd171d1ebe1e683d905de22ec03687a7177a22fc5c68ac704ea0a3c13b8b9b0f5e2e3a563c64b009e1a7c0198f9d1e5522fe2e185c91176013c27a83cd07b20bbc03687a70d3e2ef445f8ac70c9608bc7cec7df10f23cfe84286ae958f013c0ef81db17ca13745638a9905fa029c0978baa917f) (ReplayFast.packedGroup 6 0x30f42478c5686270c4c616848f18990c4e2498499185109ce29581df03ba10ac01f82230062002413984a70d3e1b6c5d28c2318be0a5c256879906263b1462b8c3d17fa136402b843717a11a7e049800884e7002404985c909fe076c01f8009079a07641e985c304e60a846dd87230db6047c1198611083e0852139c03f113614ac0ef81dd0856088c018803300120f641e682e900ba06bc13986190b9213fc2e386af0d3e2e345c58b911726018c32880990f323b1475d843b0db2148c5d081c50afe03045d2469f85a61a7a357c3d307ae275408f88230e520e4234fc2730c3200145f284d90d0f34ec256452b8012194c0ef81dd085600fc11180310946016444d83970a56185418a81d28c2b0f4c3b6452b8b8e0a943758eaf0afd0e5e1e98f030ed908ce1e983d71e0614f41c8422d8db62ff2049c6db170900fe1ec81dd07a6077c295809316c62dd45b68143045a08cc1868b7f05f619d41cb8ef716d600fc169831f0ff21fdc75d887f0c2a3caa1cbcb6d16ea2d8c2e483d30b860f5c2778b71091613645bb8f030a7a2e0c1cb8b6906e62bea119c22d01262db45b1852b07b207741e683d303be0c345bf82fb04663bdc25182e916d60b4c562423396ea2d8c2e485c309de2dc426c8a9f0d322c2a116c09316da2dd45b1852b0012194c2e483d903ba0f4c2e185c703be09d413f908316de3bdc36b8f0f09de2dc45b3855516ee1364293830d16fe0bec5864093801214ac32981dd03be1864049827505020a5c8418b8f180e300477b80350dae3c3c3248c031782302426c8437104a06dc3d08bd500c60252049c61901262e3c032822d04660d5c3434233845a024c5c780650c3207740ef8ef704661a1e5cf8573812e27cc070422d81262e3c5cb861903ba077c2478b931dee08cc1388b9e8127186429580090ca607740ef80350ae611d43438ef70126301c5f0849905a630243ce853d17822f5403186671cfa1e646098ebb0a8a08b422783390d861c52049c6190ae614ac01a80650d3e314c24c8c5d1e0614f40498c7317be1e5c33c83731d9d1a7e01a861904e11a1e01a86190f4e09c432446719f522f92324cc07091e300a138c06504e203822b9c6190ae600d43248065012e1e5c3cd8869107e03846298f33186919266038c0309b234ec04e46479d6e3e3a2b9c6190a5610ac00483d903ba0f340ef8ef709460ba42b980650c8d15ce2b986478db630522b9c035012e1e6c41f879710d21e6475d81df03ba3bdc0ec821b01c22fdc169822d125a24ac51d803100b22f340af878301aa143c629452b80162e6c5bd8c4f181a31940328281027e00d40ee81df05f603843f587ef0ff63e6c18f809705a6123c5f88ef718610d5e01a803b17250c4e3cc8ebb036630f2139c28d052e2f8a119c039006a2e320d9c28d0a55005602b83128017002c0ee81df002a3bdc069c0d3092a2512069cb75091a2dc200ac00b0d16034c5b18b7f16d62dd4169828f1cba120424b81430fbe2dcc5bb87fb063e0bd417d8b6d0d0e005413740d3893a0a6c24a849b091218646148c4d172e3e8c629800518820b4c72e87df0fc61fec7cd831f05f6301c689877e8027317435d8c2c801708cc14d86190c8e00d4009800b125e0a6c2e485c30b8e0d5a005c0350c320a6c0ee81df1dee002c4978c26801700d40058c410cda36e2009c2330366191c14d81dd03be004c62680d317de3bdc616800b80162fb2069c29b0d3a3172009c2330c8e0a6c34583d9079a09cc00982e917ee00143348d6d17ca128401a81d9038a06e40e78d69177e2f4c15d879700c6054c48a8913152e28c4069877c80271a2c00482330c8e1b9430c8035053607740ef8ef70c9230d433480130d1e190461b857317ae018c333879710d20384601800903be077477b867118721ccc0e78c168ce315c406085ab113515ce0ee83d307ae076c0df8573035a305c81787330b56030461c46498536004c35d8efd18a5191e14d8647171a19142568f9b10e21a3c3348b9e8c8f0a6c0ee81df1dee2e4c2568f9b10e21aec5cf43579b4a1a74624423384662dc45b1835716e912ce2e484fa870b01cc3cf435797da13640a1881e85e70a3c72e423396c607740ef8232837b15c432341b383ba077c0d981bd16c62dc4119cef716d60a3c34e8b7e837b0a6c2c2800903ba077c39e87370e620d5c77b8233037a2e845fc869d18e108ce14d8ba317f61a7463941bd83be077477b829b046603045d28bfd0d3a06f2119c1df03ba3bdc14d82f3174a08cc5fe42f38aa21bb40ef81dd1dee197414d83cd07ae1d4c389835f070a0bcc256c09d1ad205145cb42f38cd217242e185c70f323e6c77688710d1e19145c68005177e00d47c686d31b4a054c3418bd30af20bca1c2c29b173e08cc5fb43578b86171c60b8c37187a0d5c61c41b38b0a0024218873d0e6e1cc41c2829b03650e162e185c716de2e045c28b8306af196c06086ed0ea60d5c2aa41b380121cf41c281b31d8a21bc35d8fa718a50e1601d87310e6e190c3cc8f9b1d8a21c421d86bb0a4631cc63a80c118e106ce14d803b0d7206cc5c88bed183106ce6b48b89036602640318b8a837b030463a40a9829604ba036c62b0d9d002e41287a11ad1002645d83cd07b20bbc2e485c300122e740de84f51866002c5be804d177a01b41c280a918a2)) (q (ReplayFast.packedGroup 6 0x45ce8053044207740ef8ef7006210ac6198477188d00262e4800900fe1172004c001173a014c11085c903ba077c018842b09fa00045ce81df00a6170c2e481dd1dee13b40a48f588003033c0008bbb04aa06cc30e8b7d0502044c30e8b7d028200045dd80cf0c4e318c004803500ca025c3cb8f2d10d21e64126821b0b92170c06784f303b2076c040807d188e2f7414b84230cf6232c22f82ab0326063c5388a1f01aa1e0a313c61d16fa050401a8065012e1e64762811300022eec2e485c3019e13cc0ee81df0d162fb46198ef71042392404085ab0979044e30e8b7d17ea044c631849b052a189c60780651f21189e0008bbb019e01fc004411380022eec06781130367303c03f800a82272fd40d98c3304aa18745be827b0225095630e8b7d019e0952089c61d16fa019432b8035028217242e180cf09e6025c3cb8f2d0c4e044c22946278946221462341b38c3a2df401a81b28c3b00045dd80cf0c4d00060008b7d021a172406784fd00f60022309c62908a5000608685c9019e0004005845d810e13f2000cc0f0502033c00082558b92170c27984830936123c6238c631866195c76f811380320022000c0bd026e0184607800117ba00d422e879705f2044a000cc0f006a018412a825908ba1e643cb8ec51e5a2214623861310d2096c1b580008c27184c337867918c631bc18a84a31b3230ca12cc483093612646238c630a7a316a000c7971e5a01840ee81db110a311c04281ad0af200047a881b7183d09561408c0e8227086c4dc886904b20954089861d031a1df2313c075001118660698931185102be6248bdf182202bc62e46158bbe0fa43a74563810e36ea254c1db042911ee140829b18190bce1d7841e8547046c0a74297981e2f746238c1f18a219ec24182848153029c005805f00320f641e68b63052e2d9403f80a905e60bbc5be82d716da0f641e98b7f061a0bec1518275045d0bce04980a8845f0bec3c080e08153002c14b8b6500fe2db45b180a701520bec5bf40a996ca01fc5bd80a905722d94054807f16da0a0c02f808116e619ec12c87eb0ff608bc5be87e91d760bcc5b5865f003211ec16883b1049511ee5b2807f16da0a0c02f808116e619ec4a440a980fe2db4141805f01022dcc33d82590fd61fec1178b7d003202a418f4449913a05aa151c7ed21062a4a14bc10d0c8d08be16b831e81530b44169902b16d5029e05380a90c322d8a057c5631e7102a6053813f0ff9029e005807700f201ec03a80a9039a029c0578563039607041178135175e2eb46da8ba6845f2e445c78db5171102be5ca8135176502a65c581351751029e5cc8135176d002e00580a904461a1c0ee81d90d5e0a5c13a82a3053e11ec0538b8d17362e7c5c98b91008e191424686bb10de3b1475d843b0462220429183391712012c0c440a7801602a411186870d5e0a5c13a82a3053e11ec1e683d905d217242e184ef09f6050c14f82230d0e17240ee81d903be076c2158031014e02bc30a84ff025e0bd41178449091a1a7a23dcb971852314c6278c19000a1a74248847b189a31041ca873318a90a5e35785c90b86002c05482230d0e13bc1ec81dd079a07640ef829709522e5c62784b3085636ec01882f5009a0ba4002828f05e628b454c87df01b2389a254c00b0152088c2e481dd03be12a402686268953002c05486af052e17242e182230d0e13bc1ec83cd07a60ba43698033009612cc6dd82f5062212a40a1822f023e1122117cc3117ca1b54338822f05e512a65cd8b93091a12a236acc31051e2f92369c5c903ba077c313c031095b10ac27d429785a212b414b86d2895b0134313429784461a1c2568297091a2e6c34fc2d317e10a5e1118687095a07740ef82970d3e10ac0188033009612a40a182d309b22fc440f8f28895307645c68b9b173e2e24328828f0cd2346c35d852710de2e6475d84a90462059451846af8b92002c05480090ca60a9c34086af09f51b4e5cb82d3000912b62568b928d5f12ac34d40a980160f641e981df03b6191c18680a88d3f17242e185c7172a0b4c6d2468783ba077c214804f0061191e2e484fe8c2b282c4d580df13a912b61698be487070f641e981df03b60e06186812e852f1164259427387620ac204ac0970f323b144648f2e807f0f4c36d876a801712cc005800907b207741e681df085600fc1118031006609cc5cd8b7b189e186414b865d1dee01641748bf117920a34169809509a218543238c59095a1e643cd8ebb0ff63a0418f8c1d05ea208c1b5838107062f6c63485650641191e250889b0b3e113a30ac4d103be07742158223006201645e48ef717e20f341eb84750932141444d844f18b215142cd8c6706ce0d0c56740959736077c0ee8ef717e20b4c146842b044600c402c8bc90c32313c0198095093231646898bdb0cce1e6475d8e810a5502565cd81df03ba3bdc5f882d3051a10ac111803100b22f2430c8c4f006602545ed84ad0f323aec74081b718390a5e0058273189e2dec30c8b9b03be0774215803f044600c40198c31091e136414b809517b50a5e0ef81dd0856088c01880331736313c0d98bf109b2123c30c8d93183a0a5c343452b839e30720d9c48f0c8e06ca139c03f04e60a942b386148a1f1b6c62b44378db630f204ac0630a1e271c04a427380121b6c2958273170a) (ReplayFast.packedGroup 6 0x194401d803f03b2077c01b8097031e1e641688ec51012042201bc145189d004e01f800103ba07640ef842900aa13ac0848f5905ca04c45f880390026303411182550062311402f807f012e2ee43cb8f2d122e3192009c0390262019404b879710d20384632400d806a022c00081d903be004c01b8033007600e41b7810905ca003201bc0350966004c01b842b015e095402a8c28815f12cc0098037015e00fc0ee81df037a3bdc0028c53180e191411441bd980606f40328bb10272025c49a8322815f00fc02f8087015d00de00984b3007e00dc18f805f015f02046038bb5027202ba18fc0370c8610c4009803f037a24d418f8061064604e404b43238f2e3e6c43488711e9a0c8a18fcbad18a608a6032879e837b022c1c18c53026219a460380650c3100de00984b3006a06f4098842b04aa014c01f800103b200dc4378ec51d760e1408382d110aa00120dec035096610ac12a8051007e15040de86bb179906f601f84b30856095401a80530a8210c404e87991d8a0d5a01bc6bb18a5004e2598035007e00dc114805500a2014c18f814508f6190c2a086bb19422fdc5e6866b1f6a31cc610845d0d7614b435c8c71037a004a23dcbe50c8a30d433487a888bb3a0c4124357807e1aec35c8bf706ae00fc00943578c8600fc7da8572863f051401f809d006a08a40298055007e3e6c438831f06ae3e6c438803f06450d5e01f8f9b10e23d2a18fcbe517c2190c337868e845300dc259842b006a00fc00081dd03be095418f84d109d60514114845d012e1e643cb8ec510d23ca45f28c0304421574018808106ad11760ee81df00be0194018822117c108a601a8037063e0514259842b04aa022c01f8229056a11ec04b806108ba025a23dc00109d6134401f87991f363b144388f291e96300a22ec1dd03be017c0328031175a052445a431f896610ac12a8037006a00fc0ec81df02123d641688131063e21543f18f9b012e0194030814917590c7e7ac81310002077c0ec810905ca0b442158255007e2f84032822f17ed00de259842b006a022c00081d903be00cc01d8039006e095422e865d09d60c2422b810909420b945f7831f177d11765f28bc50cbe0a64172824b06a60ae21c2c4d1096a0dbe2758c2886af07640ef8bb1175613ac1728108850b00cc79d40af9d16025a01ac03f00160dbc22e807f08f600d45c78c0518223e346034035807e002c22e807f06de11ec2a8807d00be029c33780af06ae00d401b8b951716151c5cf8b89070a0a143208b910c3e2e82057c00b00be029c01f80970f2e21a47a682fb0016017c01f866f014e01fc03e8bdf015e0a142b9c1cf18411546005805f014e2e6c6068c65006a15ca2a3cb9b17162e3c5d1848910b112d63218f2e88f711ec2448483189d11ee622849b18811176785836f801602043234323981a304435d8c0283a33b4c3a7403f800209d401f81d108f60c8c14c800b010e09d401f81d106460a64005847b00fe3c2a191c29b051a2fc20e8c03f03a209d40548b7b05320a3c5b5429980a60a6218fc5510e6e2fe214cc65f05ca091a0e8c03f03a10a5e0a6809f001507460e882598032012400541d184b2072c60e827503a209fc6064259839609d40e88299050630020e8c1dd03be088c03c86870062002c215814d039a12d405c41b3828e002a0a0c635006100060008c508277193c1a189608227274406f89ec80130f641e681d903be040c083805305d5000609d8001173a00241ec83cd05d60534089413b96fa07440a08bbb00c204ec0048bf5007200045ce81b300aa11d4241849b0932311c6318c5b0cae151c21c8bcb0a8a39f463641d180022e740d9805500122fd414681411776018409d80390852025c3cd87fb03a2311c12a8c0f05f20c8a12ac1dd03be088c043803083a300245fa8039051a05045dd813b00c2025c3cb8f2d122e31aa0d9c00917ea30cc32880470b8617242768141177600045ce81d903be06cc098825516fa123c03081d1012e063c3cc82d11d8a04240288bcb1f6a223c60f81cf18b509561ec83cd03b2077c02482eb02110746004828d17e906ce0048001173a0f641e6819585d6044a0c7c651008e3d1c7954141801200045ce83d9079a0bac0a481138b9207642e181df020e040402a84ec801300045ce85c903ba170c0ef822100a60024607811302823bdc0188c3309da10ac7ac8c470262063c0a38b7d0076405a0c7c001173a077c02985c903ba0504110908a828305042e484fd00ea2df40048c0f0282311c089814505023f720a0c05f022600246078001173a014c2e481d90b86077c03d808116fa2eec09d8141186613b401d810905a20be41408617012d05060428bdd01022eec03d8b7d00be044c0048c0f07b20f4c0ed814106160be41408a6d153a11ac550819306dd05065dd813b17ba044c0048c0f00022e7402982750282318c3378285183e0be42ae87eb0fde1fec7cd831f012e0b4401b888706a62f2a0a0cbdd1776303c1ec83d307ae128c155830b183e0e3417c836d15f1044e0048c0f0226017c0a08b7d0906126c247849904b2311c6318c3318b62f74040879d17762f2c09d8037031e09d41558667032a307a0c7c6591e1d0506089847500022e7402983cd07ae01ec623848108ee11fc6318c3318b60ab432c879d1fa209240e883628227))) (q (q (ReplayFast.packedGroup 6 0xbaa14bc4ff0b821842142c0bd007a112212cc1a308220e3212bc3d5079208d41754255861a0c440618fd8845b0fcc7e483608453177c0f241bd9a32158468b409d837a103404e8775168106f620c840d1506100420b8aff13fe043c1168b3f0bf607ec3e98eb908262cbc114809d037a2d02116c40d013a2d043ba822c8467294c06c8b3a845b08a4206809d1682168c3084229881a02745a089ff0b9a17842f385e30bca2cf45298b3b168603641f481e50f9a22ac7e341c783ca06fe3e688ab0e9d06f674b8610831f01fc7b140a9815213fa04ec40d13fe10641e983c70bfa06f40c7809d0a122cec26285f11dca13cc0f8865d068205d421c41bd8832103477f41b38d9a3c4a0c7c5fd081a2d041e9818f0ba2173c2e985d516762cf45a1853f14a5063e206841913fe2d0454185f90802105c57f810f0f2a07ea069c0d903c902762068a830802105c57f89ff021e2d042fc81fb0f96217404e840d13fe105c2848b3b015f407426280a99ed2020427d409d881a27fc20b8aff06322b4c07f8b3b0ba2181204bc35f02e23d5204ac41903fd024e27184e70b95023e14e8566811b0df41df837a80cb01947a6408b80b23c2201fc5e9098a3bd201dc0790d0a39e201ac1dd03be02ba013c683203d00060008646800712446de4001800600ec000808116e6009c5bb807f16da00fc5ba847f115a2dfa000c08b070600ec0018b7f004e2ddc054803f000217245ba84fb08560954019805500a2014c5b88b6716d6122c293865108763b1443786bb0069022e001803b029202a202fc3b30561011603a81b280770a5c01d800b00f6011201dc259011d009e0e68001000600fc0138475096612845b884a716f6190c215803b04aa00cc054805116ce014c5b5808b17022dfc33486bb1a3621bc2918ebb04620ce438a87530dc900ee2508b71094e2dec321847516da19bc6778ca116ca21b4434808116da19bc23a81dd03b62dfc3cf82fb00de095c2318b6906d606b201ac09316f5009e0018027015205243234027804e000c0548001061212cc01a80d316f500d6054803b0ca602a400c805100a622547818b8316d62d9c29e8b690b920f341eb8b7509fe0e0c01a8b6f04660d7c1b8833d13ce142c2d18b16804f000c05484b3085600041e683d7011a2dec329853d16d2191c04081491e060e0c5c18255006a009c0288b6f04662dac5b3835f00bd0236001800101520c245b884b3085600fc0468255012a2db40a48cef16c90236046886f0d762dfa04ac0030152023e01d8000811b3aec028805316ce2dac44081cf16dd022e2968343060d019e02386511e5501162e480750a0500ee0ec81df020200de36381028007172427d85c90006002c04084fe801b02041c140038856000c12a864701020032013c2a10531004e0138f4e800712cc00c800b0b92000c12684ff001b05241c14003801a000400181450a1d000e00680190016014c009803b00ce0154019803f006e022c046809d0f323b1475d8045182e000c5f140458032002c02a8053000208b401f8001008a10da046cc2d17de306c3288fb4808b1944022408b8b8e170c00c800b00aa01442aa803f07b207641e982a50e46158c1888f491396268c0b283a7138500de00980190016014c0288bbf00aa2f143288033007e17240ec809d0f323b1475d8fab1e5613441688037020d019e00c839680bf0cf41b88b128077004c00680190016014c0288055006600fc2e481d918062f045f08651180e051404e87991d8a3aec0e3843b046230240b284a7135600de0a484fe8027003400c800b00a6014402a8013006e192400680190016014c028805500660004329803f091e0c4c5e380050a7a00d43288bd91832199c3ee8044806f123c0008653007e301c5e3808f091e11d444a855f06260014781853d0ca231545ec8153006a306402283710fb602340cc4035854a3c3a009c019001601546018013028a30a2009c0190016014c02a8be500a22f140068475006600fc18988950abe19fc781853d18722f5c031866702a639f43cb8c37011a3e5c0cc82a506e2305a006c08b000200d400684750612034c0068035000211d41848c31091e313a006c03f07b20f4c0ef81db001a019c6068095188a004c00c8037026204e41c08bb8806f19ec1424013801a019c6068065006a004c618803b011600fc000803700be025c5f887990cbe0a64172824b1d8a0ae41a98355179214b46334095801a019c6068065006a004c618803b007e00040ec81df012a0064040803700be2ee404b8bf10f321e5c1728ec510d2042476184d11b6d0256215800d006a07740ef809517e202be11080530061025601a8067001a303401f8065002630c401d8037012e1e64762865100be01445e481c71f6a14ac62c4067801a00d40098c31007e019c215825500a2014c5e48bf10ca200dc7da8095183a018c5ed81bf013a31643cc8ec5111d02560068035002630c4033842b04aa014c5f8865100a22f2401d803f012e3ed43cc8c1d1d8a071c0e78c5880cf004c618803b007e00040ec81df188a019c0578bf105ca014c084803709a20252057c067002630c402f8051179200dc3288067007600fc00080971f6a1e643cb8c1d1d8a3aec796843b0a5a071c118852318ce316419c865b0e2e1bb46348857037e2f6a02fc0131862) (ReplayFast.packedGroup 6 0x102c5c14b8980f23c9a0f7c07903dd2e161f98b838eee107a5c0c3f303d203a442b835e96ff3b345ab83f3081a107a1bdc54d0d6a0dea5bec0791ec506ae7aa81ab1fe91536360854c96e73a741ea835e8d5f17b43574b6588262d925b8c5db09b61d3a3abc0830ead2dbe07f85f10f592b36566857c96db09b4411826b010616025b5c41910f9055e196815706bd2da61748b6787aa0d9a5b2c7290ed92d8e589835e958f098c3498ac7061d2c5e16183f70d8a1d841aa82ea95c705dc1fb8ae28ae707642b983da96271b1412b4b0d8d0618ea57dc17f06c92be611a82ec95c717cc82481f105ca1d8256fc6c705d92b3e23284b6958f3e6415c47b58f6a15f2562c6c50ede404a550c463096d2a7e3e88904953b3a6c7884a978d0a0c32549c23906bd29c611c836490ab105c18686850d711fc642a80951d361fc243ec87d0d7129b681084f094831dbc7c14a3b83f628c6086901c943f0fdc11a86c51eba095c509c17b06bd282e3618f1293cf042c10a49db882a08524ebc68d0e8527560db809493a3118c28049c78b7e171427a49c3a0da00c24dcc17f065a066a4d1c12d20390e160d2838492c313746fe4949819e071a214c7d70f8a0fcc2ef842904521d3c1ea8fcc928b05dc4964935858e0f6a498c1a10fe124be03a80b8925b03fc3f5492b9452043c524492583820d920cdc19b1fd121fe094887e924308d415949178f7e155248ac59f0a2a3e121c1d01d098a04a41c149138bbe1d3a483c40703f511560958454915b07741968e92911f177c1f488cb03c5049e19786ed0a7904860938120910308f40bd83648fbf060407d45678ace220456d87df104e19e43fb47df91022b6c2b38b21104e3c3418e8ab50d3202dc324887505721aac13181bf14b6226c36786330fbe3a12440c56716420fcc320888f0656104c4408547115a2c1c5a98a5b0eda1c9c21487d110f62a2c482c10f080e191a43dc259034621ec137488f8ace2c844828417111e3c32482c6410f31237e8198fec91a30c6c58348cb9d522102464c23d1eb522fe7b480191ecd22ee80488850c7515ce1f982dd0ae522b61f98413065607640bb853f07b60d7c11a823f05ba07c42f687110c5a1c841c78391010609ba44ec71106c5226e0ec84c50be21ea427d488f85863aac34286410f5d222e37b8740910f068c1c246d78bd21b5a33cc6990cf1221634a86e091030cac20b82c31d263aac2e18001014e088c78686ab001215348358f610d3921fe091803090fb0454432887b80fe02523cfc3d507960f643cf487987aa0f2c1b04121824200c243ac23b016e0aea437c16d006110b621690888deb0cbc37a486d8bb6177c5314859882e3b5a42bc32d006121560d081fe907f3bac25c482b835e07fa2b3cb210ace207a30ec5e9087e18742a9482795b60c6458347fb8ff61f0a0dfc3e70bbe06fc30b481f95b60ec43fb48098dda3c323fec89f0ff71f2c0fd47f7863a2ad23f5c5f103e11f7e231872a8d3b1c9c34e47b98de21caa3dac5c509f51ebe186879d06211eae341872a8f533c342e586830de215d439547a7882e1c9c390879e8f4b015425f47a182ee0d9a3cfcea51e3a0f6a3cec07f03dd1a7e25a83668acf1a7c36086b50d5625f44c080010ace0ec43ccc799160d1e6e209900b0ed9159e20b90011e1a0dec2b3479986362ad234fc08f12fa26041f986e30dc21a54348869f07e6076c20c834b0eda0f5416282c70c761bb437881b703fe070c094836702b63b8a3cbc1c306cd1e367928f691d39159e755812b0acd1e1e19783da8f03064c0fa477f82fe0d9a399c6250c421caa178c2f106cd1a7e34f83cf07a21d8c17582ef04420d5405485c509962fa234fc4ad07e61db410a81b70386072c0e781d90d3e3a941a583d5058e18ec37686f11e820d9c7c2823d1c923d5423384b68dd70f6c75282c70c7512b621684ac86970fcc1a5408f87e6105c1618eab1fd60bac047876c8dd3015422b46d980f209aa36bc43f09d91b5606482ce8da716747f046bb847a0bb2313c43f0c4d0d2e175834b07b51ae620c876c8d5f06140f8469f87e617c407f81f106a60bb234ec7210c7519e612f80b7057119c605b84be8cd70b1c7b0464f8b564102324c6990dc1191e2fd81fa8c8b17c41fc80ff038607c2321c23504ae0d7a320c6990aa1189e2d585588c3f064c2fd81f88c3b1714276461982fe156230bc5df20a9179e25a8247009a12fa178c3d505e115ce0f4835e8abb05dc1fa81f08aa302dc11a82ba8a9b0fcc11f829f85860baa01dc29f007509c6140827087af19841eb437d898a0df22a3c4132059150628a90568a7f0fd47f2453d87e63f8a1adc49d06b514b60218e808a5701c43d5450f810e3d22194c21f0651130e21284c2886f0f9421b422987d208a2281c5e30f59139e2eb90068117198404544b580b63e7a259c5f3209911ee1568fb688bb12c47584449810e226a21dc05b110d10de2ee907a8857060c0f8442987d2177c3e287d703c63f7c420441184be3dba1ebc44f0be215321cbc5d920a9034e2ee80d2870b105409681fe870713ec2e583818d0615d4239437d9b6613ba1bdc37b0c760cbc749437b84c63aaa1b7c35f0db6095a1abc7771e350c8e20c811d0eda406c04a431f8bee175430143138bc61842183cf1903f10a861e8829d878e)) (q (ReplayFast.packedGroup 6 0x2d8e0678b628f170cc4208416182be05843c542498cbe01341244bb78cb20bb23e7c7cf10312ed63e688ab1d3d2ece36385248f3b1a043ce4bb187c217640b281e297170fa42ef87c50fae2e2a5d7c2c3175d187e202861e91971bf44654baf8f1a3aaa5c5c2291d4e1d3a57cc7c503c5016e02d8ea0868b1f1c401834486f3064c2fd83791fe207e2563c6550e252a4e06c809693cf102c20f49819d660d2204bc5df07d2025c11448a38056007c081455d91461574147828d1965157614588a285e7014c028835e82e31dbc0854083810605c43a4885081072a4c1d889e705e625f44c081710aba0fdc57c8083202612cc3828a0b158e41a24f3c1710e92214409882f313cd2a4e04182f30c55284e0f4829906c9226601180190209207e11c8a1285e72be420581710ef60fdc17944b98d22119425c44f58bd213d42e2855a8d3f0fd40c2869f0ab5203e16480eb1b55202632c865506c91e9e2318acc8acf04b418741718ace05c4041881e8c571fdc56d4567875e05c21ebd031061d0d3e319862b0e5509562ce8515032f10fc76a4171971609540b88af901062b6c4c0831d156a103c1fa81d90f4d05c612a817116ad0606407889882e3065c549825517162be40bb898103020f54186832f044e05c43c6418182620ce42b38b4115f20f544c0808315b60cb4197822707ea0d3c7c181810d5e07c43888b4f07ae17c432d8ecb01b61ab42198d0283030c347c181810f1914fe342872a832f2e2c12a8a9307ea07647528af91e8a020c29f817713022e8440483f50e2218ec357819711362b1a549c41715f129c616480cc85b70894111830c84ab082c5c5419787ea1abc0c281968303095402482bb0db61a5c368818084c73df416d41818c761a4c370417182e20f54196831108aa0604538417187ea07645498f4506c60d840b8823b08aa18ec131830e8f4f0cac12f8411071e06bc5d087a6975b2eac7ba4b8b82622e2c10a8a5b01062b6c5ab86170f9a22ac57c901113462d225c5c3eb17162be25d5c05100a60d925d4c5e91de91f7e2f883f50fbd0e0e1c186b8974f14742e54a9387ea06045494ba586c62e845d1c6ef0e21065e5d0819706bd15762f9855c97430d7c33183628b7320dc39784df0b7214ba5cec2b3057601e476e4b8585320d7a5c1c5ef0d861d825c0c17b14e12d8e3558524962f05cc43f4b1380aa3dd257cc08306ae209a571c31915b5287e2f484ec8adb1c74289858b032615b24edc77b1e35232e46586168dbb10345c140978f9a025a0d5c6d507b5032e06584cb1bed048632d86550db9020e04181ab024208d41f983b102ee2d8a468c235076208b23ccc71d0a260c1e2fd83068357048411a808307e61e64366829f01061e6409888d1042a260409086cd076208d41f98b1315f20d7c1758b8501fa05b41e881aa8f3304c404181210762287a2b9cf6900323d6a090c79911a20484041813105861b1458b8b810be6276a254c4630af90486468897d13021e640418b9d115a0b0c09884a915c6220410a8121062112a60418799173a12a42f986c50ae512a646882c301060fcc09884a91d260d3c36282ea973b105c3cc457387e62e742b983d5069e0baa5cec3f305da0d740f8479991a21e625c2c23507e6095c175822d06be0b1c382870b03820ac415d868100263b725c0c3f306960bac2e183550ec123461d788d096ff115c724805505d12dce11f82ea91a3020c1f9840d0ee6107a365c3f30e161b2c3ad47bd87d2034a041c7bd082e020a3dec7bd076223423dec083079e0fcc46882350a7a0d7c37b8083081a0f443de83f302fe05dc5b98b4f14b61f342eb83e911561d4435582ea91a3020c2068ab5010610344684b7d89a614ba5b9c15d02ee296c535c3e91d2124ae232850087231b1c371437ba01209a6353863a81070e44495897d1302020c134837a94a3251410a437b81060b0c495839112fa26041bd878c928b0fcc4a2492b875e2e121bdc2c307e608d417586ab00020dea3c6cf0d0d0a1eba1c8ceab01050996195838c81070994583831b04ca020c1d88ab484cf10cc7194265875e020a0e3c0cf170106f61f485df038d025e4558750806f00dc174408387e604c45c2898112fa1e343cc823501060cac132826706be025c0de8214812f060404b41bd87e60cac0ed89350a7a08d44be89811256068c15d8b9d0721020e5c2878d0f3208d44be898107e604c4041821503c205dc0de835f05760cbc12b86812011020e5c2878d0f3208d44958082929306d4158478d970a25f44c081310f1a08d41588b73125608540508097846a0fcc04b492b846a1ef41f981c104020d7c4a48a5a8f1b2e143cc41ff90fe07fa369c6d30e5506f6411823504460fcc0988b7d00f22dcc76e878d0c5e06f404bcb7f1d3a0f5404b41bd925628a452881b5039a16045358193037a3452041c2bb0d023b7403f8082973f1c441b04b9d8dda195431d49498bbe0fa41ea82571d3a1aac4a44b9b8d2618ea5ccc67d0ed92e5e7928f6905dd2e5623184fa97270d7c5c8c3d505d12dce11a83f3009601245b94b8f8e220d9a5c6c0750172006c09749f782ba074a0d0c87f03fe13fc0d089f69703181c1144083810607fa5bfc0f9170110a61f484288f7b2d5c1d78b7e84d309a409887bd115a077c00080a700621aac07e80089717) (q (ReplayFast.packedGroup 6 0x8041fa876f09fe14042e084cb099a07c40828053187209c41d883d684e3073c1cc876f16ba1ddc4118c07186a17e45cb8be90c06217442f8861100e1f5c3c88c470d161b8460686cf0772303c32d827105f21cb46f74c478e8a1d0c37b871b06ce31161e7876c98730bcc5d58f930cb61f7a5cfc62d0c421c420c7c221044e2e7a010c021031e2dbe3638b6e975f170427d454d80fa01d40e9418f80421a7c0ec876f031e105c5d78e930a9a08d47c983b12091063e104818e986f0f5460f4c29986a2e5e61e89cc831f08043bb876f16ba043434f818f0ec62e5c61b84fb1ef2171403e8583185130de5cb82010eee1dbc5ae810d0d3e13e46148b950c5d2e5e0c7840104021ddc3b78b5d004204344e68b971ef201d403f8c36972f04343b78b5d031e10044e6802107a208043bb84f901523a7461a418f804230e410087770d3e1db40c781d907ea12b45cb8f7900ea310461e8c34988308d41394c3d880e101457b4c398ede07641fa869f004208043bb84ad0eda2e5c27d85c51ef201f45ae810d187216142be8c28987308040ec83f5095a1db45cb8f7900ea1a7c0c78777021a273461bcc371ff230d261bc3b1186b26dc53e831b14dd2e5e5f2868301023c945cb878720112e7e31c8629173d2c2e18b8b0920222c0244ecb0515660c5c56c485394de29f418b8a728043082401042cf8d320ad472484be804300843b1841708020f3c34f820107ea1dbc3bb8177059e22fc0f885c116ba043427d8081025e006c44e86250c661b3c429862f139a2fa45858a7c90a71b845ae8b950d3230a44294c338bf207ea44ec5bf113a06dc0e783b1039615fc117862108e61a543708873097d30c60568c2c952b165c54148539862271454a8aaf156e29bc28485f910a530c661889cd080a27d418e8ad0986329cc18e89b6985b10bc27c84bc98430c644db4021841200823eec40713990326537839f150100863b683f503b23a9434f820102ee03241ea832d065e00843ee8c15895a11523eec2cf117e07c42e0842f0c6e1dbc5ae8777021a30545f48a7d0bf21f7260acbe91617100c4e687eb936e0c64539427188060ddc3a08ab70df62ac2020cdd11c3e37fc67c8cb1008204fc138478d8a16142458546378eee18be2cb8593167910be5ca87ab09f5090612089e315360c7456142cf815e1faa120c24113a60c6c54a4241862e0c644e240218eda006c0108019025e0c343c68685076208e40558c15057503260bb876d07ea0764752869f0ede0f6c60f80c90762072c0db81cf04820b3c44d812b1ece07c42df815b006218dc317842f0e550b3e6108633059d09063b783f50eda05dc60f83b1040207641ed80c9021a0064120812e971f165c5564b5d8ba617442e78b5c84831db434f820107ea1dbc3bb824100a60d9c06086ed0e221f7e32a86e084830fd40ec87df00421db41ed81f10b82173427d868304821e7c38f8b8f1853306c2fc8c23080a07ec3e5885d0c0a163c5028c278a122d1a611c58f1669306e2c78a88971f306c552caa515662e3c5374c1b98362b4456c8b8f14e5306e18e89f5140a26dc5c7c5fb0fbb101482c424184820d9c330805c8d3f08041fa81d90656104c1ed8ea50eda1c843938b8f0d5e17b474d87dd0d3e24d460d469f89fe07642f68e9b07ea104c19583db0d5e03143b68ea50b8a132c34e82cf0e1e414c34f47dd86560f6c0628ea502921f741d3838d05e601f47834b8f88261db43b78b8e98430b3c311822e971f0cac1fa8177074e307a117c247171d01866928e1f196237440308281045d307e1b186ed113930760fe887f17430cb47f4489d9742227260dc3f503b2061435785ed05ba3a6c1b3870f0c75306642285b0982b1dbc34b86db0c761c442658b670d51304e2fb8852982317dc2b44c0f95860f9c5844c0d981a303c18e831b1585303e5588fc7156d30365048fc714052fa657b89f506322b420fac40703ae07d25eec4c501ee3be25b0c5eb0ebe27ce1e3876a922712d48128f7f09e10dd61f487c50fae08a448980cf17b90bfe37f8be883eb1f2c403854f03ea0bfc1ba435b881a1da2032c06513e60d6a596c4530ab12cae5958b6116592cae37e8b2a909717b42a047dd90963d4a04cc0990fba3caa009cbe5002618ea016ce9b1e69004e009802d025d30261e3875c980f0ec411c80ab05610cde379833686f310141bc41e787c2079a602c22b1569079e2ec81e6945307540eb8a288f1706743c54c0387f224b2215c5ed07f203e42154b2b8df62caa600c0551ecd2ff628d85ca97f717b477a4bf98d063cd22b3c25f0acd2fde2898bf5886614ba5f8c2bd07be0f125f7c3e30ea12fb6310865f173906ce1fd81b297d30f845f444e98cc213a25f4c98117612f9e7b2890497cb00ac012812e97c7104c3b64be18e3a162c3a0466b8cd61a725efcf710aad2d8637f8b6097bb1aac1764bdb88063f025ecc15d0ab52f5e34e876c97ab1ca47d94bd396420e7459b433386660e3a5e8c25f081e3aaa5e7c51f02b52f2e5e58143028a322a5e6cd35027233425e5cd0f027e33425e4c33507b500a6014801d02052f1e2d28bc588c612f25e1c5eb0a2a167c7d6857c97832ec475484e6977f3aa43de42b38442088c159498182ca26025dec04902052eee0d18094977317bc36187ac882307dc0c590610821) (ReplayFast.packedGroup 6 0x13603d804d0171023e04785fd00261dbc80e85f50eee1fc410a488596ca1122440c5f91db207e23f8c4ff099a172428084190d72275441580950d06068c2bc872b0c720cbc37687f1183e0d9411e8b8107963b6c120487d809a24ba43dc32b1de11f7e56889f51d822932338ca89151a2a1c37d86708f7f07f40e9478d8a1614144e446bf8d7e1e3413e829519511e3665182891b351afe6df8cd304f637a2178c3f300aa016417846718bee180c42e885f10921f143eb8c1103ca1d342898a68811f1ddc009808f1dfd09665b2841308e61c9c3b6423b87aa0f2c1b3408f811e131427d876f0d721a0c11d84630e3e09647a186c70cd61c44468869a8cd70fcc11f865505d608b41ea879684b3004c20c808f098a13ec35c823b025a2d9443e871f08c61a0c09184ad04b2301c1d88101072a1b841599074872b1b6c34b843909e1096609689c48477023c26284fb0d721a0c20c81db010212b4239826704760fcc3638ea503fe19ac07e872b10ae21fc19786ed05ba05b41b3423b811e131427d80810d721a0c239812d0832076c25680130ede1ddc12c887d0e561bc411d86db012609043388395039e0ae22a6c1cb06c908ee11d86e08623163c2c98b4c84b3099c35c86830e420e9c12c42678d7e221212cc32b0e222eb40ff9075044609620ffc6e109e21a64810408f8eee004c0478efe837f0204341800b0aea11ca006c00d1f59023e2fe80130ede17d425681db08321ae418883f31d4a023c392871f0aea402474286e10c76196432a8f5d05da0bac0288b66811f10640ed831107e63a940df808f025a04a409186b90bfa004c3b785f5095a0d3c399854d09f6171420c81db07e63a9435c876f0eee07f413381270dc203044408031065a07fa093c73317321cac093869a84cf1ccc22785fd0b5e1c6c1cc83b10c5e099c4d48a030d4a2822133c62f04ce0c6c5178ab1156e1a9637d902684cf1e345808b0304ce2bfa188c1bf011e04b435c81290246076c2fe80130ede17d425683110e4a1c7c0d2857509f63a142e2857d039e071434f88090dc2030432f83648d3f18ec388822106c915d62ba8fac8623106443e86b9069e1ccc36786e117321a6c3958639065e1bc46038031126207fe0b6815a837f1ae420c81db011e12b400985fd06220fcc75281bf08c61c9438f8e85117506fe20c81db07e63a9435c876f0bea12b41a787330a9a06fc0e783f303fa071460f832d1f2622040ff41bf87e61dbc35c8733083207f40df872b173230c422b883e837f0cbc376869f037e070460f469f8396070c25b8e4906cd153627c8bf886230c442318541972a17141b7c1a50b4a15f2188c08f025a1ae41a7876f0e661b3c370877704771a6412041bf896e074c0bd8456811f1ddc0098eff08261db43938721065612b400981db011e041c7ad88a307e624d4028823d20121a743ef8366811f076c209876d0e4e1c8419584ad011e0fcc49a8ea520121a745db86e0811f04b4209876d0e4e0cac5b284ad03fa0e9c43d82650446023c2248e850d3a1a5c11d86e105760304492408f8826004c3bb85fd074e07f41328223025a1db4393832b10f6076c38d8b650ede17d425680b70d320aec37088751c921aac34e84bf107e1a942c284591f5a3d4c28883dd011e26a450189d31402282406f86fb012d023e04785090b62217442f88490f8a30440698a58811f295456a81bf169501d62c789768043073c2aa40138412004c010869f040201d404742e58c3e2bda0c2c61f13e9055e18c8b04811f40741fa86af030a13fc28085c5099a023c08290011046055c188823506dd055e04783f50d5e06140ec81570b3e312437082e508ab0b841af83cf10ad055e2f683f50d5e06140ec8f850aaa1c3c81087bf08a61b840e9846308ce0b940ab81ac811f17b41fa86af03b201541798541079e0f5442b407580421ddc009869f07ea073c1d8901d03b217b474d86af030a13fc28083d70b8a13347c285550e1e1c1c02a902108a60414370892b2012243c462831b1281004e0ec80210bda0fd4357869f04021dbc3bb81490026284c1fa86af029207642f68e9b030a1314490842b00ea105c4568ea508a901d60868f6900ea01fc2a68c410b0a023a490c4c512423d9c45f859f05e6105c78683d5065e2a5c395401387ea008410086af029217b40c2869f03b2073c0098c008f5320841aa8558811f2d64614401387ea0614496842b0396073c35781490bda07643d48a131d0a17147c285550e1e1c1c22984bd0db61a440478012980324845094b598ba617445a54a138f5213ea490c5c5098a30042aa47a989f21ea405448578eda1e1c3d548078a162d62010c209004118de42b83da86230ec44904271861e09c41d8872284e3105c7868c370621095e2c985971419008612b80210a021ddc31b858f0b26118c5a6425782ee0fd43b78271100e08d41d8904906be095c3608f92900f008413890010ede1a7c1008777184240040bb901d16ba0fd427f850111be17040f88a130dc2312461a8b970e5a2bdc4f18807027a3842509c3f50d820b948258a12989319fc253869b1f2e19648244c218ede40745ae87770396073c46f8c35172e1cb44f18c0d827204f46634be994e6308453e49c58eee0902403c0c9073e2a6c08789c48e5b0bf417c8dec84e305dc010901d0d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d74317830f0d7e29bc54d872d172d05ee360876f0ec61a0c3c341098dc20a644518b5d0d9e042432d8019175609640e7862f0d7e24b43968a9a81832d7434586db0cfe1a6c32c86550cd627140848399039e06dc00c889520b61c6c3178743112e211430185f90d490186047812709fe132c3b78061016a1a640a786e10dd212fc0e7855110ea1b3a030c0c10eda0f1c1e7808f0166049c280814f00c2129c0e281cf170a1b82030c08f0166049c0a780610dc21ba425f4061811e02cc093814f01821db4209840107a20f1c1e7850108ce3c3449886b908c613fc26685c50ede12b409880130eee1a2c36d831116ba09cc0bd82d105d608f4110803100a2056c0c581b711020324030417b8212014c0bd8c390732311a139c897108a180c2fc86f081831d8c04780b3024e140423384ff099a132c2e484ad00261dbc3bb814f040609cc25381c5039e1b84060887906c909ce067871b0a02118c233892b09fe133426585c916ba12b413983d711be1cac3998639065e1bb431b805106ca0d9c1cc83dd07e61b3c370868b062224b439687431122225c3e2884503ca180c2fc8a2284e70e9c13981af00a2088c132427386561c8460f869f07e61a543d2810880a3014443741bf84b2208a0accc0718820422093c1590666023c08c811b0bfa004c3b785f5095a049c3b683cf078e0f4c0df85af0ade0ec440f84fb031e17144ea8030837f023c0a581270eda104c0ac808f0666046c08f811d021a12b4009876f0eee17f40df84fb1d0a17142bd82730db60ec45f682bb046a1b3a139cb5d0dc21a4c76e83b11ff212e20dfc3d30236047c2fa8fad104606fc36d83b1057106fe1e883c70dc21a9c3498697112a146c31d83b1031d049e3b18159011e0ccc08c811b023e17f4009876f0bea12b43bb81270d561b6c00087b91d0a21e40a588ad0575049e0a586e10d2e1a4c08d811f0bfa17d4256835910ca06fc74281270e3e18ec1108272824f047c08e83b1024e04345ae84b98c5e2e5c5428a83151229cc5468505182506fe0a481be86b31a5c7638693095a0cac1d282590e4214f427d8e850d3e1724065869d06b20b3e11182b082b3023c199811b023e02d41d882cf082605643b642cf8d320aec15c8e4909723b720acc08f06661a6437086ab000202d408c811b023e12b43b7876302b23a1443c82bb056a0e947b14159811e0ccc34c86e101821c6c08f80b5059e16143558001023a04342fe80130ede17d45ae877708b2118c2c18fad06560e94390853d0a42056460f83dd16ce19c42fc89cd0c06101c42f8ac3148e2dfe3e284368ce329cc51280df0ce12d9e54289cd080e2c02167c699059e12fc25e88231c920e9415d49359c9a39842448cc69263237c7938be28adf13e42b748798442197c16f86ce8f7309642c1479786fe13ea378c0c915122a0438e86a5951a2a1c3528a248c6f18e4029810900620fcc16e8bc88c67007c084456f8ade16ba2c1cfad0d0615d43dc4333811e0ccc3708633107e1aac00081190236047c08e84ad00261dbc3bb85fd0292052c37884fb1d0a17143cb86cf07e622ec46f8637039e06e42d7818f0b061c7c39290088f2f18a432f865b124a00c4196816d02b606dc1b24637811e1ddc3b78013023a047c08d8119066618cc0a4814b0de213ec2e28e850dc21aac000810d095a1b3c1f988bb10f218b431886890e221d8c16f82e907aa1e5a16fc3f305be08f431b487987e620fc35580010ede2d743bb878707a21d8c174822120121bd41aa862f00832e5c06480408f0f0fcc3b68ea51d8e4024197878705be1e5e3cb88789177104c752879a8de317f4370883f0d56000408685f5095a13e412c8fad037e1db41e783c707a2100449886f0907f197422746f1907e11cc28e86f10c52197c45d46f18de2088431a82e90d9d20fe236862f16ba2e5c5418a8515022a1c544871d1c851bc65ae84730a36402449a4633811e0ccc00985fd0c651ba632e86e88c671b8408f876f0bea052c3198e85107e12f4724865d038a073c367836507e6412a319c6e10d5600043b784f90ac6118c7d686f10eda0f3c1e383d1126212fc32e845716fe007436786330a4124c60e281cf17490cce04780130ede1ddc36d833312612a5e1e783c706cd284e025886e93ab067c2c149c5975608b4084493190d6046408d811f023a04342fe85f5095a05240a5800b126213ec2e289c50c5219644928031065a05b440481b702b527165ae869b17320f1c1e8840105de24d631788d0926319fc44a8fad0d36147431486591177249401843338db6023c3b787770d221a5445d84fb0b8a3a1408f811b04de046408e810d16ba12b40a4814b126a0bb41998585038a073c498869e866713ec2e28e8504de2d7425684b708ae007c31d8333138a0c4449649c58e3e3e1a199c413074e0cca49ac26f16ba0884724863b096e0cbc2c281c5039e06e40ad8031047a24c6490892d972e214a490c41306671c8419948bb88c613e4047811f02361a4413786950db6047408685fd00261dbc2fa8b5d095a1ddc0a4800b1f5a22ec17689210de31d8c378842f0a420e9c0ce8264924b05ec02e48bb8bfa17d45ae822111761fb400e85210de224863b68401062223464e6885291770fcc17783d1058e2fe43b648ad856a0e9443248a3910a1c8a3f8c1931101) (ReplayFast.packedGroup 6 0xf441af876d073206dc38d8fe100da032c54a84051845032e1ac8c1b0bf207ec06587d3171e308c1dc880b06f20ddc582406d8d7e2a92020c08f0292023c0a5808f01821b843bb876f00260144017811b04b212b408c86ab0002050403686c10d6a0fcc0bf804105d20f541e8822506ce1db43838b0c80830144009808f023a1ddc0bf876f005e030408d82590dc212b408c86ab000205040368359023e0d44086822106a60b7c4108061008210042ac846d0dee306c2fc81fb0fa21f5c7988b550b1a05ea0a0c5e9007e3b947d68473089614647e7406d8d56000427c811f0232046c08e810d095a01b42398ef5029605020b9c6290c6a1b3a0a0c06d08e614541ac86ab125a05fc0b981f7048e0d94387854b0d9e01740a0424786b20e640db857f0e36091c1db83b9181e2a545c785f903f61f4c18b880b06ee2b42123c853187a032e2fc81fb0fa21f2c3eb885d0e9e032a0fbc32d055105ce0bf8353096a074c2ac83150dee1db420088530bf207ec3e887cb0fae217479880cb8c0a2d0c2828b4a80db188403640c1805e023c08f83510232046c08e84ad00a2004c3b787770db6032c27d85c50b821314178832f0d362e641e783c707a210041758359021a05fc06085570dee214c2fc81fb0fa21f5c2cb817a819719fc810869b0c521c3c2ac818702e500be047802f019606b605984bc81971a44028808f005e13ec17886db0ede004c26283590b9217042e28e85023e0d4408e810d095a1ddc0a4817f0aae1bdc383863b0442089c17680c103ee3e1c2be87630316032c1ee81ad10a507de26285c903ee1cac3b68401071d07de112822706b2104c1d3887b071a0f740c58c1b035b17e40fb87d10fae1d344c140c191a210040d6892d03160e9c1c6402f811e052c0174061844203043839008805f119427c808f0232046c2568051005e12fc21f8445088e1b843558001068201843b7814904d21b3c123863506ca00c40db8ba084d30fcc5b480c18d56000411082df20120f3c3b18f5680c3152c29d8fac805f014404786db00261dbc3bb869520421194231811f0236047408684ad02920304005817f06b21564383806103a6062c017832b082607fc0d6858f113906b642985f91db207da017c72b035a1db401783d104d10186810817f0ab21c1c1ac846508c60e9c1aa806105da1db41e884010d4e18ec496838f983630cc3e887d7124e2c2c487408f80261ddc2fe808f04290cbe410832e86a70d4c3d4435d922e155a1acc5d30baa1744532435180fe24c2199c6cf0bd22fe2197c55506ba154a0b9c17300610c8e25f843f088a1b3a178c5c10b8a1c3c32b855284cb006c00c812e8347150c29c408f8d721064028808f09fe140441580950b8a17040d0c683037215e40d185570e0e1caa047c051011e068443e892f030e072c0248777025a09941f9824084cb1ddc1af83d505d209020d0c7770ede004c028808f05e213ec2628e85064604a40968931095a1ae420c81db03fa26e40bf826510420cbc1f98ea50342015417483d506be073c199434d8a122cea199c3330b2e2ab44ff831b15fd0cce35f8aad0f1a24d2197d04f0cba1b82132c17f137213ec26285c10b8a130474284ad0ab6155437b870f0e0e16140e7859f04ca1cac31881a1209e08f42ae8925019e1b843558aad0f1a16c442f88370fae3cc455e85d109c10bc6094812d095a1ae420c81db0d061ee423985e90ae21c7c0bf87bf0f520cbc2a582f10c263072178c01f089a18ec12086b505e10cbe0bf89b903b61564387834d06a207fc7528107124a0682191c129095a1ae420c8b990d3618a43878657064613ec2e285c10ab6061c58b43239e061862047c08f00a109c60bf8554845f0fcc45d41ff87e61baa047c129025a24c425686b9083207f40bf808f015a072c60e82650c7218c421784f90da5023e2d5817f03fa12b435c81d3074e023c25f8c2d088e18e460e408f8d22018427d86d30b8a1704383855680c3118c81087e50ab101460478051203a046c262900f09f601840df8149029607fc60383b1072a0ae20ffc08f00a240740a4811b098a13ec0308259201e1dbc0098127023a04343bb80c10d8e18bc49640c194da1b82030c08f00a2131427d84650ede004c093901d0232046c80784ad0eee05240a5826703fe1b6c359806107620aec15c82b30472208c018863b065605b40ce8bce80c3407426284fb029207fc35986c70236002c133814b08ca0474086900f095a143c03080c1125a161425f85e720e221cc2c1876d079e0f1c5d18360824f174c2ea85cf14d1030636384c509f640740e181cf097e179c83888730b061db41e783c706ce1bbc11740618656104c1d3838f0e4209940d7869e80a3023c009876f024e018406084ff099a140425680b1029e0564111808700a209640df8417208e0f2c138427392c238520bdcb431082294a084c5970b262622042c41304b20e9c04282648183023c030812709fe133426585c90b8a1404256876f018201ec13986e1014a04241f9807b0ede072c0da81c102f6063c3b68031079e056a084c6cf0c52197c32d810884e701ec33f869b0c52196432a810994261532060c12700c2023c28088a3061e0c8c27f84cd0996172425680130ede1ddc0a780c10dc20a6408483f3117605ec3b683cf04e607140e7835e84e7)) (q (ReplayFast.packedGroup 6 0x19c61fe81f08cd70e8c41e464f87d6193a1bcc327073a1c741bc465f9b3e0a04652464f86560e8c1b1464b88120e3231bc5e50c6b1dc4308463384fe3772318cc19115108c60238230865b0cb421b46138c261ef230cc21d043e0f12309c0d91f7d179e1f487c50fae2dc411445c989b2135c0de45af819e06f204cc64b0131160e123890e8adf1c34287456d8cb61d4c7b9455d8d06216a2a8c6610a6d07462fc81d08a9b219c420453b898a3bba118c6510a75059e0a9804302ce1ec43c488690fc619dc118409985aa0a3404c454b86da253a2a2c059009e074a19fc33d067e35aa2a1c0051c2e0d0c6a7453d8b8a17042a9453b914210f229cc0051ce60cfc70c45378bc2166c744450f86560e9c7bb43bb8b261bec2ed87470a2617dc80c885d10be1cbc3eb852f0e9a1d2c1dd84d3102513e61f8877b141513b6361876f0eb1138635b8f6089971b243848760897317dc2c78602894f0f840f144958bf615b222ac5ed0c9d10be1d58678885b10143c043b987561e2a0cdc16f03350e962e9886c872b049453841d18ba607421c7c40f20c50dee28285b086ef32e42468cd286cf0f9c3a6436187ca07921aed011147105b621b8ad082b305b40ac4355894216ba1a9c66108ad0cce08787dc865f071460f432d9d524042191d01113a50c56087890685e304e409a813d19050b860a2814318f10b7e2ab85550e1e0b3e02a8452859b13ac37442b9859a1aa214ccc0d0532051464942a98c760b1c1bd4299981a34ba138c5c50b82155a134c3e503c5099e1e783c706c1068611081a0845f0fcc17588c905dd08b62f9876083ff22dc18b88bc83ef08b44108558837f0fd435740c18a3203020d1c4951c65068611282ea830f17442e78b4482e7337427841598a3a07da0a5ca390632291a0a0c607086d045634d867f175d02d616a82d31a15023e41f86e0810f331c09f8d06810b195c21c40758ba6173c5a840518baa17442e78a608083163c2c98a8e805f31f40a18cae804f0fdc8338760802717bc276400d80260144017800d008202c427f84cd09961404216901d029e009c1d8808f02b2091c03a402789fe132c280842d0ede1a642d586e1097e0c8c7ff802680eb05fc2168087089206fc28a81f7082e270a022c1150af50106009800d00a21ddc2fe84ff0a0217142e0821508321ae441581a1012900360178051001a047c08d8119095a010426284fb016a01d40a38045028101d626284fb016a06fc25683b102fe301c123808500ea00c205ac4c509f617a425680b50d32119437086ab0002172c28b90750442088c15a4041801a052c028802f001a01042d584ad0232046c08f83b10b3e091c04284fb1d0a1714047803103720302047c3b1048e08e45c082bb0e1e1c1c5cd4085837e225415c4041801a046408d811f02961dbc028802f008212b41d8817f011e13ec74285c50b820cbc2ab855505761c3c38386930109023e1d8824702fe06fc603808f0062225403ac51903ed010625680b50d3212fc25e86e1088e009c0b98031076241dc15c819d1045009e3558001046a08bc4118fa4801b00bc02880130ede01d402084c509f602040c381a3001a009c786400d898a13ec04085e9015206fc77285370019068e25684c509f61a6478f82671e861b8405786ab0d66105c78682db00020cca0c3c4c509f602042f481db0d720e0c0d185831e063c7c7a183a5175904760c389b4808301d40e681ff00ea00bc02880130eee17f410a84ad03b61ae409681230762167c4dc824710fe301c5c0811d16d61124342870f1d0a0102123c221059d04761d8811d0a8a2e020ffc0510b5601d20c3c9a1086e26ea047c08f056901d6017805100261ddc03a411d830e08e402e408f86a60ae2042c453003e18ea03ac4ad0bfa08540fe81db083204b40bf90770156307411386390c5218c40ff88c512820c6449340618b2e2cfa017c08f005e01443b780610b56140427f85c50b8201d437088a30996172480e81cf038a07342cf8085029e0c2414c855b0e1e1b3c1f9845480eb19fc8108f9702fe156a030c08f005e13fc2e485c10b8a1404028806100ea1b840bf835d0aaa0c240a740758cfe0bc434d40618eee1dbc0098051011e00bc27f84cd099617042e28501203a12b44958467023a1b8483986cf00c213fc2e4850108ce24ac2e285c10406118c08e86e10996407483986cf1cda12b411783f306b202cc0bf814f0aae0b84383885706f6100403a86bf11ea24643f8890a823b408413840cb950a01b65398437144900be0478119023612b4028806d01961b843558001005e13142f4803f09f6172c23981410a3218c4078c0f1006100be009876f06b2023c06586e10d560004036802f0b0a047c1a881190236047408684ad00a21ddc0a481cf038a06e42cf817b125a0fcc1238b9304420b7c03087630d11091e27c847303461a0c622836282f70cac209838c819701b4017808f023e047402880130ede1ddc36d80cb098a287c81084fa81970d642c2810d0292073c0e288091d5e1db41e383d108020bbc46840c1865a3b42036c0510b5600ba020c32b08261db4390869d03fe18ca017c76f0026023c02084fb098a014401785c50b82172474280c1023e0d4408e84ad0dc241cc367822f02961b84355832f07e61dbc1ac810d0eee0524174817f07aa) (ReplayFast.packedGroup 6 0x181c53586c712da0354012862902be00f44a082230c72088438986fd042e09fc16986db03960a2c0ff4217918a22bc11182170442243c19288a101620ad43fc83ab0db61e0c4ae82531bf1089e11382210e9e1d2c1f186f70f422542012c0251306176c1ee83f90e9e2efc47040ff819e03fc0de88e0806f083c10580368b4f105c1ed459b80be249a012c02507f61b140d04021838600822a5c3e101a50096012805f121e0c7449344ed8b1a0c7a256d0350c210406113822102010cfe3ba810a83933afc25c401f83920cfc3148639003e0ec4389402b83b600aa20ec1930f31007e20e81c9067e017c3148223003e18e411088f907560ec40db81cf0386072c4ae89510e2e0ad41bc85eb12ee14542aa876f1fc23ebc01f83cd14151076101802500be231220dc5ef09d9102e2c984ac85b7166c30842d78ba6180a0e4c025067e017c462820311f20e64111801f04420eac05883b1036e073c0e1820912ba0ad44a888e1064e0de417f897712e214542ac81c91f5e3f82084cd411b1e0d0c6b74025867e0ec4012402b88323a92012c40b026222f419f839900be06dc0e781c3004a249c4a8895d11c20c9c17f8971005608544be905f0baa1f143e6885f11563a7c4c18095178612e44bb402b92ba25443148639040e23e41bc89770a6e18dc389402580be249c02f840b12ba0cfc10088f912a20de44bb820d044608840e582b50386073c09888bd0c52007c31c802b05ae0f1c01285f303e2041401f8717170500964be89510c52088c01286390056260c38986fd122a105c34c8109128204bc3968d3885af017c16d82d688170eac19f43ef8eea0c4a19fc8a100be249c19f838d882e0b6a19fc8c505af0c644a042478be619c202fc40d00bd07466d482d51c49063e2d3861082030d7c0bf818e80bf0894113805f07e2074202fc05f048e089401282270836040213fc22304421afa02fc24704fe017c1f5893b0c5218e4389889707d6248c1f788dd044210744478e2d1b92057419f405f848e017c13fc225004a089c080c3db03b20404005405f883a0fbc123805f0202088416b87808203007c015814d0201091e02f840b07d6106c123854b04fe084c1c6427f87d6106c123854b07de007c015827e8a9718a431c871304460884481889705a509fe16b827f041e040213fc22304420b543c3827f19d90e361f78223044a236c48e891b041e177c45a90550f861f2c10288f50bf20c541c6440b844a089c0e8c3db041e22f202fc0011d4a017c0e842d39146197a0ffc223044237141418d9e83a307441118225061a083c0ff41d1881607441f783eb0c5218e420e87130a96192c11080b1116e22b404b82d31b91192e05888d48a9702c4458440b8446088420581d1841e22d202fc0011d4a074402f440b88360ac202fc05f0816152a02fc2230442017a2a5c223044a240c18c838d861a24220e8c3ef07d6074420d8131003e00ac08081c1036a084c102864b081621fc46d891d1216246c47a854b045210142fc813d0ff507460e8841b056507461f783eb07ba08841c68143000a0b4c109820503a10e3600f802b026204041578223044e088405b838d042606d40e0854b113a23bc4ce88bb012d227628588e51316227404b454b844608840028cf319ee33ac2a58ce883a324ec49c81d111ed152e19e854a917b007c012802b03b2040400548bb92ae1bf44ce48ad91aa1bf446048a3851a09dc656403787da007c1128221005600dc0d048a18162091a325c223044e192a44ec9550dfa262a44bc9230dfa24ea448c7291e19102e18e8223044a0c6c493891f08160c3243fc90301ae236a43cc6b10ed60f1c1e8875f0b821aa243ac69d0f6d1f86392876485e31c343f042e185e20b84648813f19c5040e0118019020521ce23187188f33162c3cc486f86560e9c1b1486d8e8e175c3c244e185961382434c58d0a1616c2432c6551d8d215e2fb84ac83071c9438f863a824b17e418a40fb87fa17cc0c180fa819b0b0c074812501991d863b8853387ee1d72286c5d902ca14ca051c0ad014600c2008c4810a1a3cf4008429d85860a7475544ad8b9e180a142ca6b050a08a2166c055059a115c3308760855312b41544027895a009a429c4ad17ad211e256887e8f3f12b43cf469d895a1a723cdc4ad0f3520f6256900882fb12b40be4839895a41a2415c4ad20e9207e2569066901712b47fd47f1895a3d52381c4ad0e051f962568f108c7712b431d4031895a00c23f1c04f00f612942398f37007e114a3eec04f08a119be33781ea8fa71c547b885548f731a0415381ee8aa714542cd85528f5307c42aa855700aa1984272845281e30f541e5835e81cf12b407380f0806b12b401a800a881310243d48d0709ae34023d4c4db09ba38ca204ce631a22136471f43a382ee3ff2147c40907463b22145c28b051e09dc6e947a58b1e3b023c6c8190b1e3f523c5c28d04ee0a3c65547879b2e0a0464f466b87d619aa3c0c2d519e11d8e3e283608ea70434067814e8e130f9416b81e48de306e404a46ed8c021bae41c88628dd300343b546d38ede400a367c6c320250e364a4838c8d7f372413b8df88d6f176437f8e988d670fec362875a8d5f0fec7eb45339762211c29940f581ea06fa352c17918051a7e2f586898ef61b1481b467987e21b7233bc77b1e45))) (q (q (ReplayFast.packedGroup 6 0x27343c8810f12862244786895f0e360e743a086f70dfe24544b946358c6a08244634635884e109410088fb03ae17e441d83c1139a043c4a18601882e1ba22c4c59d0aad016602c82cd05ae266c4ed897885af14c416b86be8a6306cc1ab897e872f109c21281d70bf220ea166c05911da06cc4788427084610941cb88d903ae17e4471840d0a620b3447987730ed220ec2a4cc4b0ae23182166c8e30a6206cc478839711b217e41664531836623c42e989db11e50b5e2fc82d6872f0814471435b8832220a02cc05911c60d6c10288d886b7075c02c88e3072e06cc47885f7084e108c2128603107621743a3884911e630443b9871b00b20d6c471439780b206cc47885d311e6238c2e884f911d101660d9853b0e06082429885f700b2080447e856b0da6258a02cc703041216242fb85310a1217441cb817900b210842138425038a18046178c2b0a910e5e2e88421084a0e5a2c4c5890a610e5e1cb82468b1317dc10088b30ad61b4c46145318a621dc410585890bee18d416686ec8c6b17dc3b8874712de142421384250402180447d885d03ae204a298c1b30842109c46b8995133e14242fb85d10c6a05740bc8531133118d60d9899f0ba217dc2848421084e108c21287e50c02217442f8849106e304426f871b01b624f41fc81f10bda08044cc863512011f960d9899f0ba217dc2848421084a0e5a3b8c1b30ba6176c4c947178b9e17444c742cd8e8e0b32381c0f30b1217dc35f82d704162612376c20111651afe105820111f518d62e785f70c0621743e581251e1a253216bc1d7084a109c3a385d30f0a217c16b4589836614ee105897e859b109c21281d7107507262e981c91031022e045853a845b10842138425187e30ec41d408b8a32197a02cc3fd0be60b3412380590116115c32e822c895f12bc2588e54872f033c37684de811b093c04641b384261c5c40389790c6a25a42c48703040e075447d85fb03661afc4c241b38422231c10388fb0e2e1c0c40389790a461dc43f28f83128624143e887c5106e0e5c4058929036625ba38bc21312e616a438b480b8842109406c85dd09bd201e2d187168fcb18d44b485070fca25ba38bc21104260fbc4b78717118e1c0c2ee86130c6e261238bc2130e2e0fbc4b74717842618d44b485070e2d184e21084250c251fee53585df1dc10df626285e31f06407405482651dce0df421c47f9898a3bd428a81df03ba1fe40d3846f1fc11fe60be8031089615523f2c4c50bc61b0c3bc8bb900261d6402a8e8c8f431dd43b282970c222ebc34190448f3f0484763461d83061d922d7c44720dd151e37f850c8a7b0cac1d38546838f10fc0e386f70c3a14f435585af1e3d1e6e23187b486df118c1b74635842618d410388fa8e2f084446346358e2e17942d686348f33075c21384250b7a1f640fc47178e2e1e6a3c0c1830aae198483747178e2e175c3a385ad03ae109c212821104261c0c46387750f02204c3e187bd062625ba3c0c5ad0bf61e644bc47178f021c5a3cdc21313091e663cc8610826f075c21384250b7a1f643e681fb026e07923ccc5c117291e1e05981d28f031dd40c7474b88c623b238bc21312e515ae2138423032615ac42687d90c3d0c1e38e840503260c1a381c20d0426238a35fc5d70842109c21287470df63f0c41a44e18d061f8a238c083140d0b7616e810483ff201c5af40fb898a0ff40ff80fb03b217ac2e5830109c2146402f8671101e1c642388030881f1094213878481d7103c40d4025887e16ac2f4817908aa009455385190a2e15bc07580a3159d071e2f4888f1082057445481c7154d1ade04088948d3b1b1437146878cb61a8c02f401f803e21d2051c01f0145060e00f818281cf007c073455d803e1572154c01f0551009e00f8026805b007c0164101803e0402338c01f1829197e00f88468c97007c34e463b803e2a7231cc01f0f3518a600f883c8b37007c343417d803e05f22c1c01f107115be00f882a8aa7007c40f4539803e202a20ec01f10b50f7600f8702871b007c3f2405f803e18ea018c01f0061009636b85c5032d007e02f801f004a0c5c1c68940827714a4021813a803f10741ee801e89970034085441d921e017e02f83dd85a200921e9c3d30ed50a7e2e98fd509cd08de11b829e8707015c2ac412b84c204ac187437181a6417c573432582a601a43be413b82a604ea180c5170a750bc60ec85151fb6212a173c5d30dfa224c40c422d87fa08b216dc6550ca61d62169c15306e2066215ac05b0bd2271c5ec42b383b60e0a145c59f05e109fe202841c84a7059435b422783522f52112c5e105b5063e2f0818e84471dbc43c42218bc2154a10bc3f70add07fe2f784ca834319547b9415f87a21e7a080c41310a503fe28a859d095103ce1fe80d58ede282a01bc76f16c100ae07b8ade804b166c01b859b044a088401281a105da18241fd83f9019e25444c188e10bbe08a43e688ab103100961c6859b004a1b1417380cf12821aac31482230c72260c3a381bd01fe23844b680f30bb62314113831b113e243c06a83ab076225744a8871308060c9c1f186fd00562f9447c81d7021e153c69e83011a3d035648786290c7208842c182b3020202dc36d89510e26259c2838538804b166c112822105d2166c1fc88e10d560fec4c181bd071a0fcc4a886151152) (ReplayFast.packedGroup 6 0x2d34095889b098a009412c84fa893f0fe421081d90586105c1ed8eab0eda10967a986f30a7d10860f9815715b210540f98b53160a2a2409287d10f961f5c42e8b53151217e40f985d30842309c302441583e6080420a885915b229641968424882b055c56c8a5908322d4c3748b1f1d3e22a430387bd168e1b1c20a442787c207920d8c697036241e2212c9a3168d0e6e284842515b2108c19685f90735109628485d310b22a242fc860510be1f5c40c8601163d10864a286a50841108e2e986051d7e4042210cb1f09ce2d3220ac4c516a6106480e86e90eda04a43aa8b1f0d0611cc5e086d71699104618a840f9eca417a1e0c3e701f90ef62fc879502490e6e544820114b10c9611a860884f709ec21c4007800e0c92142c007050905860038160802f001c00b4397800e1df21c9c0070f050e1e2eb870117dd0dbe20983558eea1daa1a2c2c3082a076c786885507b63aac3798f530e550bc612f9053021a1042169c5f30d110a4621b8165064e08ac1cd8344851317bc36687ac84f70074290422d8f1e206207ecfc71d7e102a009c6c503b620742f78bb9098a004c37786611e0203f4154843908ca1d520f9c357140904de1f8877b075e279a02dc77b0cd501663b786ae800f0164298858f000e0d5c4bc400780b214c42cb8585000e10640ed8137007e080c0d2888317863f842318987131a016c46641378a6201642c9813680b3001c20c83570a6207cc3b6871b00b217dc4c289790e52257c3748953073a0b9a02cc1f306ae016429885d503aa109c212883b0e8e26120f9c171000d06ce28a836e82671f0c42e889f04522dc43024007800e0d5c47d405b80b214c42ea85090c25001e02c85310baa001c0998396800f14c42fc80590baa0754213842500b6001c3a383e90b7a1ffc20787cd1152217c4208867026f0d5c4b9400780b6001c178853080b7016c099c747026d016e003805903aa109421385310baa17e43ff88a90366016c37b8841026506ce02c81d50a6217e42ea8425084e16f43e6800702ba1a8c253817f12b1016e02c85310baa17e4212842703aa16f43ec8585000e156402d83b707c20fa43cc898512b2062c32789650c3e266c1d785151f62074c57d857d00f6166c33284e080b7016c02c81d5084a109c29885d50bf21ffc45486ab0c2a04de003813386ae261202dc0590a6217542fc8425084e07542de87cd03ca033c2c2855904e2103c42f86050ffe22a40038ef900b618544ca8505131a1b8425184fa80b7016429885d50bf2109421381d50b7a1f340f280cf081e217c302800709b626544b78133080e251c75a89330c2e016a099c0590a6217542fc81d5081e217c302813700b7083c467400780b6001c007c5150bd61dbc3b287e10681001e3b7805b0abe14c42fc80590baa108c0d983970c0608b4630854907820ef4625885f18ee273444084a10f8a33740f281e317fe003c00381cf039a30945c382d3052204cc1c38666836707cc10781b283e7162429841b383e601640f081b313b6085201bc639006d016e298805b0dda09ec4bc80590a6217541cb83bd0bf2180c42f87c503c60574397856b12e6016429885d50842109c31d852f12be254c37b83f710dd09ee29885f900b601642ea86ed072e1dcc29886ed00b217540d98423045a312c1aa8c6080b7276c4bc89db0a6217e42c7856b12be276c298858f00b217541cb83c1077a12e442f87c503c60574211842710ba2124608871b1102062c430879110c620cc3e5805b118e2414786894280b7085c38d85310842108c1c98399075624443a5805b12d21a3424f87450a0a1bdc20d896e80b7108421185ab0166302c6218c2f16f209ec14484a300b62fca3a5c4230e9616ac6218f0d0ac51d2e2118449039e310a1c9c71b08460e4c3a084490ede312a3a0c5ab0f0d1c5e058814e8dd71bdc28746bf8bd60f743ac46a380b2075421384250ff518ee02c84270a8d14ee3b78c090ed50ee628d86f486831dac1e983c70c76172c351875e85ff0c9c1ce82fe85af167c16b408b8896022c80e42d78bd21fe202cc1b300b214ec47841df818e00c20d8c0ab0772028401840fb8a0a181202cc0fb00b216142cb85930b1e239c47588ed0e9614542be819f034e06c45ca85c1099a41bc2238030836314542be81a7036205f455081df099a0d0207dc05905ae03ec17889db0b111ac6237857c85e3164c4cc42cf898a2e5207dc2d700b20b3c1788179048e033c10082090b1e234c47f85f90d6226446018937063203ec4a546b1884210942e8850909be1bac30242f18b1e266a167c585059e212c22386b1034e067c018884b122a198428a81790bda07642e580c7099e07c40c183c70ed90b3e2cb884b122a19840bc898d048e0bc416746b18a2a12a216bc5d30e8e016421384250412082c38b86bf03ae17e4409885d0c0a231c28586b105ad1c5e10585888ddb163c2c989968d6300944b445898b2625ca16bc8c70a1225ba166c5ed0a2a162202cc2cd03660b5c02c899f0366276c4bf46358ede404c35886bd0c39016602c82cd05ae18d4376874101e61c5a3a0c2cd00b218d416b86ed0e071dbc80984b30d621f841ee42f185e205e412346ed8b9e17440ec8995007e266231ac2cd041601641668427084a18d44a98209118e080447d81d70bf220ec30183c110c2)) (q (ReplayFast.packedGroup 6 0x1596289858b0a8d087e3a285650e7d087610e821f0a9d1e0626084de8eff1c142c146e7907e21ac373477d8b422a823bcc539029d1dde71a8e6109263322142c153050907c60ec83f903e1007e310801e899f1c843258583099d1dce569843714a50fb61f686dc8ee311642b4475f88261ba21e5c3d507960d8a3acc2fd15851d5e4e9843713511d2e284842286470c8c504470f83063c32099c3e90ba204ca19dc3e70d5a1d1c21b80df0f861f2404b854f0fe60cea2dbc5050a12284217ec5d10b6d0bee38782fd05f63472044c14f011214e22d7c5eb0b5d1c3e6f182f91a6501f628a8463172a27445d78e8500f91bce2e286f281231b04048470b83b22fea2fac76f0be9022e0ed808a87470ec41d144af894a12ba380c58710ad1a763b7869c82cf0cf40b344e180261382004c13100111bd615688b88de717043d4416784f2059a03ec4cd00f91bb63b7822307ee1bb42a985bf0eb61af42c181830de901f623180ff0b3a01f40be87810af51bb61fb85530eb91b3608682fd0d991b3e59c901115a11b36699850105f2208c6f1438390420e0a2dbc42320221ab42db88a682db05b4526435d86ba2972267c3f70e161d6a15cc4cf0571015e125805700a6091a35cc6411fa51ac62de8f808d5f16747d84045904601142be46a387d203f2338c04f08ad19be6b182871a8d011641180448aaf0a1c33740138026155c78d466b89ba08c2254c19f0951199e34b805e814f2f340a2813d192d002600080a70d560022321c51501323e1a320c5eb1de90a3e60f828e8c67194c5db415b87aa056c3f845558c663842078c0f11d39012e027804b0aa901de03b807b1fc118c60e986b102f9155e3bb801288d711ac04440998fa6155a01cc03901310d4e02783528a9b1f443e587c50fae21742a6426b904640cc135826d0ead1876653828319910a066f3828119a1185e4d489f514060bfc4f445f584461872254c5a5095116f61f183e114b9162624e8491196d0a2e2f5828a8ad7139c33845418eca15c43aa453182fe095211fc3f30c8503a61f9800d0dd21f843b283cf0e3e0aa411f870f0efd004e07485fd00260852286c5b50815142e21884f0804f17bc013401388321ba4009434d9f8a164c31841b38ba6175452e40f98baa173c52b401381d217f410a8013036603a42fe80f90429095e2cb89fe81f31ae4392871f055203a41ad81230252004c0ed803f16ca16f42cf8091076a05f43df887d0c81024634b86e08027162404882cf01d202440098127069a03e412b885f0c0616d4501861313d214344d4434d8122004c38a80e90eaa1ae42b886130c5e199c2858e6483d70f245c8409181d217f410a8171012106962d28530812317f407482150bfa03a42fa805103b60d6c35c85750a82024412b856b0c2e16c43018a030a0a16d44f789ad0a1a27b2048c0e90bfa17d40ed835b0d7215d45b2885916d61c542af81a50f6a073c0e281cd0c26199c1a68d611c2e39447378de51b123334339809103d50ef628483bc8ccf2cf45298b1917822d0a18dc31b156119065de82ec8c2f217c3e28a030b4f26a45d889e88b1317f407482148ad726ac50689eb17822842273c1dd174d11161e382e881d30fe42b580e888570ec432041f18586169a074c20101d20fe45628237085619942c489b70bf207c4301442b8b0a14c412b41f190be03e63eb84e681d32b141fc86170bda10ac352859f109605e448a859b088a07c4074819f1f623f847b9846b01f1185e1fc86170b0a080411b862f0a63118c29846658dd200341e887650fc21c7c31482a9047e1822327c5931605185e1fc82010c2e08dc5b78b5d07320fe45b286650cce193c2d886030a1217e4542464f90ba217c3e587d7024a193a333caf7073a2bb2332c00d0dd205dc3b283cf183d193e53f8819151918ee3b287e10e3e18a415486970dbd185e30b87150c2618ec3278e210b4a0d3470b464f96ca18ec1da864f069a169434c80b71789193e0e78e648c8b38b40e78e7a8c77300c32281c51c41185e1fc800d0dd21d943f083d10e3e18a45b982a88c273dec59186fb163916f635a86c103061ae2273ca031412139c4f4459b8b36212a07cc3f902ee056407c42cda0de3dc4166459b9fde24522c4c5d30b9e286a1a6c50b069915ae28a859f109617b435281790856245433081f108a603a4254819f834e067a07cc1f101d203e2066c0cd01f23a8a2a4cb4b168a139c58d453f8b262a1a11bc2c3082e3c345b2871f0e4a1ebc31482370551067e0cf80308a633de40d387b48a43164c5a843a387f20e8a270c12b13b6055a250c20502ad127e10581568737341c09a8d2e82af04ac1cd85e51fce1de40ab86c30d9e1eb480e8b131de5055e095839b1fce055c08387790bca07cc30881cd179510862c98ae8882b1dbc4f980d4873704ac0ab81710429055e09581f3158a2b643b7831902ad0e561ca803081f303e401841579f062c1200bc369002d04ae1ab8b5503e604ac1cd82132086055c56c439b8256084c1cd904302550e6e095836f082a29640958775073616a40c787a087372cd40f9877507362d3417f8b1f076208d42108b9f173a21943b24421876208d4133876a882b0834095439b95660c6c582412b86ae105410a841503e6108424f8b5315b22a241f3831d0bf20e6c07e8ab3168e) (q (ReplayFast.packedGroup 6 0x132c54481bf16aa101c2fc89750ba2055c22a8a5907d20cb409980fd15b21f2c5a682f303f607e40bf8061021a062c0598741085603040a783a711be14e42338088837f101c2fc81bf10ba1f2c28581fa837f102c5a6800d1e4503d607480f5168d03a607a834d05162d6425b81c7037e077c074850f05160ef4208859f07760fb4298832d0b2e2b4a298c59714a50eee14583bd0822167c2fc860310be0fb43e287730a0a00341dd450f85160ef42088a5d01d213f62cf85f915ba10dc3e2885f0c060fb42874411802626a4504832d13a5077e1458b590b3e148c2038b4b12d629540ef82f30b2e0fb459d42f387d20bca0efc5f9002628042088ad4837f05fc2cf85150bda077c0df434d81ea071c25b853109fa061c2fc85410cca0d342c98a57065a2b5a1a6c5f9080e27344408603021a062c42f87870f8a1f5c3b990110a0a28e41a68ad68a832d143518a5489fb14c40c385410cca17e435384fd14ba2b7442f80df0ec515063538b4a8a63061c2a08531077a16ec10484e08b7717e4104854d93a60f045014541830e1a9c5a88593066608245044531830e2d1410485930666280225bc4cb01ea2a140e386a7151a12dc1048531151a0824512832d01d229ca298ca25150a2a1c29f85259f8a229442186fb07d217441a680fd0b923f2a25bc0130fd50f4e3e287d704522d8c30a433187d2153207ac525096e071c2fc80f514b20cc45aa83e901fa2d34374800d07a61d543b2841306021eaa07ac157080e03d45a683110b9e28c44e6446b8a6211aa292c1c7096e101c2924531801a1b5a292c6a7001a4074167810d07a600fc03a862f1399143e2cb8b4289fb102c5a844b7899612dc54444f58ba6175451542e58b4a0b9225bc00d0eca1f8438f856f0dc511ae00687650a821e7c73d44558412055a221c89f11521f2c30381f90f2a29aa179c5f91102273430182f310bd0fb628a8463016612dc22384a9099a046427e42e588c602cc43984b70236046417243bb8b3e399a1d4c77316750d7e08280c70e150bce3e28284838f071c107817715d9071e0bb84cb14f627840e38ac109c22bb41058a450baa12e442e87cb0c3e2bac1d483ec838f05dc2658a7b0bf22bb41798af507ce1d2c07e8af115e6082c5228ec10b0a165c0e38aee85e705dc4ed8aec85cb110c018417786ae05da16fc58f025505de265835f14fa17e40bb85850b1e165c32782f315fe05fc0ac853116020b7c523832d02662b0c3e584e1085602cc17283a703521d02172caf716da10140fc81fb03160434235877885bf08240df89e309c2033c284875882ef24fc265835f14fa17e42e9860310be1f143eb8177148e0fa40f288411f8a1bdc58182df07e6143c57b840511020a144e642df9606185435580cf15860cb42928b0082ef29f42fc87490ba6180c42f87d710ba1f2c0bb820905be1bdc1b38ac309c2187c3af8af685bf08241fa89150a1e0b94095417782ee1d2427a8b030412300c27089e307762c020efc1df05bd0a16034828503c50d7e1ab835e83bf1454298815903b208242f681bf08aa004c44c85cb088e077a1afc4cb06be29f45848b050dba217425c87010ba22c0c2dd8b008dbb1f2c30f84cf15ed0d7e3538b0885e7163c58242dd874e0cac1fb81d902ee091c43d835f05e6031416e43ad875a1b7227aca7d0bf213d236bc3f7141513d65818b09181e03f2265c4f50996081457644f58406132c376820509961b5c10084e11496175425c885f0f8a1f5c0b88b230f7a29ac114861510822c6c0ae80cf0d561bdc27a86128daf132c36b86ed840a27a236bc2050dad1b7e06c80d715951b5e265831915911b3e59c8fc516651afe3b78f2283031c741cf808d03021d0a030c58f00c1161e2c38ec08d771b3c59843bb8a120eea356c4c50dae40743aa86b70dc105ce07b86c702e600aa2ddc3f70b7517d62c7859314cd176679b814e89eb022c27a45bb8e1a2e0a2c4c58f02ad13de193840317e213da131c6ad01be098c80843778b060dda03fc07f0a01160e2c185890eed160e2458497093232ea2b1ccc9126a121465f437786ee331a1a8c56306a21402010c1c3039e2f7c010454f965638b229ac0ef0d750926058824883cf1a740f3442d833e416a144c0f705110cc61fb80d483cf083c1018331166e2a2c0f3876f0d4e3c8c5a98b4f085a142e08683408663133c0f3c20f15b6083c590820f0406079c1988a8b166e0de40078b5286931b0c3b7822301aa1afc1e385f50ecd0cc600f81e682df0cc40b78fe883cf083c590820303ce1b4c1048a410b062bf20f3c20914520f7c3698bd3057a2d3c5458a5b166e1bfc2ec8165080a0c9c1a481e71002201406787830a9e205c5a485bb0a6a1b0c28546c988760aea20ec4f1083a1da22c1ca4905fe2c3a00fc76f0446007c2c144ef889613ba35ec11f2039009e364802680af0ff42f9901500ad10b624a8f170859154e1fb82230eb6154c3b285f58cfa1b7a1a0c76f0eca3c543f385010d060d02090c76f0bea048435e875a8b07088c3b786bf07ba1af43a285828d4f1dbc3f086ec899f088c3b787b70e4e133a0f3c3e103ce1bfc4c042c7858e1a9a3ccc09f00610dfe25e837f0cae060a3cac18b13ed03c611a83b101e10b16162900c8f1f167c40847878b4a1e9a3c1cadb01be296a3a2c64b1e41) (ReplayFast.packedGroup 6 0x10643b6817117760d6c04a86f10e6606bc7b9827109fd06fe2d58447015a06fc02e84bf0556074a0dfc4470ab23ef402e41ab8bee0d64302885f0f8a1502045c20501ba08040ed803f01ba17a420c81db004e268c04581bb060214640b883ff0eda40740958ef30e4e15ba0c0c9c71da904ae1a783370355037610080dc82232c8c2a490111591037610180dd0222132c0df820514ae2b5c82f87cd115605c474f8b5082230374088820515ad0446101812b040603740df85f70f4a060206ec11101ba132c093cbb10f8a217c2c9850d0a8d04461018205022203761c2820301ba12842fb870110be1f145d8812681bb081406e814b03bd03761018205004e085c0ab870110c21e4406e88871499037637f80dc842f081452541df8406009c0f9870110be1f1410285a6837f08145014181840a295a095c3850941049e102802702ae27a42c38ac88223052c4d440dd873a2f82065c193030101b675e849480d3039c02dc1dd0a3206ea020c85f0f8a032a013c3390c02132c020806906721804265805b008213d401380890972217c3e28357151a289403683d3150901a6104820b17d1016e35f802680830ce430080890b1e0d5c02083390c0205dc02d85d300d2082456e8319141101a602d8357008206ca02dc35700820ce43008177080e009c04485f70666180c440885f03261f5c02d83f50412274c50489f50dd60d9a02dc3390c0202240bb83570082009c3af85f70c06217c3eb84071102064c2af86d7050a0f4c35d40418672180404480410b1e01a2020c339004e016c1048041042e1804044855f0baa0a12034c339004e016c1048041042e18040bb84070a4602242fb855f139a180c440811110ba217c0c987cb0f8a049c52684b706c203740344127804e016c1048217025628da02dc02700820ce4300808902ee016c2928217063227d202dc02700820ce410b86010112157c30c40418cee009e19c8601011217dc265804100b6047419c8601099602242fb80270082016c1058a2714420f04515405b8082009c19c86010112157c0df812700b608242fa41278412049a02dc1bf00b60ce43008177080e010401380890bee2734301810d10be1f5c10485f706ba40740ef41bf80b6010419c86010112157c03a82df067218040bb808900b601042fb83330a99016e1078339008209a40138601011206fc02d426988d6049a0dfc55f041617d202dc3390c0205dc0208027011217dc199820b037d010601383390c02132c020805b04d20824512426980b6010419c860109962fa202dc40d0dd10106020805b041203e419c86010112157c013805b041217d40208177080e22040c984cf1499016e02083390c0202242af858900820ce4300817700b6173c1348319140509a602d85cf00822b5a02dc3390c0205dc044804100b6101c01385f7139a180c199810d10ba21244d48a030a262f8c16e871b0ee21c6202dc05b0b9e1494599405b880e2204199819313e9010610783390c0205dc04480270416016c2af85f5008216cc2e78307149d010620388810666064c4d340278672180404485f70996009c0208269023b1724546404186721804044855f0996009c020831f10be1f1408e83f7051e10dc13480d515090a3e19c86010996083c5394027823a0ce430080890abe009c1078310804f0ce43008177004e101c08e85d501120c7c440885f03261f5c107875f0d9d09a6107811c804f133c19c86010112163c13483390c0205dc203811d0baa02244e6831f1102043442f81930f8a10dc1b080cf041e2cc401385ef0e321764772426986721804044855f084204ae19c860102ee101c2ea850b139904760f083390c0202242fb855f09960474134804102560f9476089bd01fa2702095c3390c0202242af84cb008204aa134c11d0baa0ce430080890bee157c0bb84070dc60cac1d38411081e0b7c18f888110be062c3e2826902ba15341f5828e881f103c48244118baa07842af842108220ccc42f89d9207e277a371c4070baa157c37182df063e220442f81930fae27f47e289f8823b133c1fb81e106721804044855f09961bb4020831f10be1f1406a811d20be0d5c53946ed8baa078419c8601011217dc2af8177080e0d5c2c4888103261f7a371c5d50dbb163c199421d913e22a43e5860704391b5e5aa852516710a16526852514b101a60fd81f900d2054c0b587b1072e256c0c98974843b07e43e5874703ae07ec10e82848d4f12e45aa464996aa064c59c461995a2149456c45bb8972127a292c58f0b7511ae10580748843163c210434d9e1a1924370869506990bce2fc860310be075c3a383e901fa1864179412b94ee288453c83e901fa1bec29285f714ea11ac0954411863e1c0451f425584ae104412a8a008ccb15342fc89b68b932a1c1e08a728b7710140c983070b6622022a6c54d141115ae4e684050d7515063ab8a008a1f164c5a244ef8b262b5a262c6bf167112de526828b15a1119e39181ef0d0a16021a6c4170e3e0d32013c6210c46009a22ac4c50ad5102e57c885e8777120c72a43ad8b7e3fca1a6c15f0f5d0a2e1f285d503c5039e2f484c50236046407384ef006106fe4d981bf135d077e51e8a65078229820dfc3c1134904ce2628755015211b42b787ac81130d5c04440f5814a1e62060c3eb0759022607481c701ea))))) (q (q (q (ReplayFast.packedGroup 6 0x47406d85090c0a217c41b858f0296055a08ec027001e010406a81110b0a05e42f682570b1e04740ab41298222161400780d502f217b40208025004e163c2cb81571676047628a8703059a3e1a079c111001e03540bc8041004a017c54289b701b614242c7859705fa055c54180f31519044600780d50222174409480db0a1216c442f8837023a052e425843109be1304385411d82221744094811d077a17e428485b110ba1f2c06d82fd01aa01040ab852502962c2436b817d082e0eac178414b803e1dbc7c18af68257212c21887810c81047608881290a12036c17e800f01aa010402f8a8d023a017c06a81110252009c53f80db0a120bf454685b110c21e44007801f0ede2a04259839d0e3a222a094c1110ba2003c06a804100be26dc2fc860310be1f5c191811d0a4a05ba088c00f01aa0104012805f004e2a140998111023b1c0c0ab41118a4a007c59840d58082009402f818701aa14fc2fc850f0b26280c1de874b0c9e290429040d5804a061c020805f004e052c08880d50cca1c5430980db0a120bf42d88a8d16a2217c1de87d70b722c2418e8433156e2d0c05b842f0b4a335409c856a8223052c01281870082017c01381570252180c42f872f0fae404406a854d023a04445a883bd0dae04ac5848b43085e05f618e8ab682df1b4c4fa414b804a010402f8027150a2804099818706662904580413396b22a1458d8b4b0bf208b2096ce4b08763722095c6ff17ed04a62fb85f9151103ee0e1824681e7091c2d7835e81ab003c1fe80270be6088c3b784b300c341941c68764804b010400785f103b2017c094800f01e603ec020815700c20094095886901a904ae2fb8a0913fe174c2c6860280c3055c079806081f7010400785f103b2017c07d812983762d9428d889b0265048e07981d90b3e24544258ba908963dc4264842c81f7217442487cb0082003c2f881d902ae17dc07d81bb203a1d54288810d08b202040fd84010eda1c6c1c08569004a0c4207dc00f01e6017c0138a7f01bb072454640d59686174c2dd406180ea12e2028c179109613ac12340418412003e07d812d01aa01440868027023e01042fc80dd001e048c0958ac30fa2241a007c051021a0354096811f008203742fc85eb001e007c111876f0a7618643b283dd02de1a0c33e8585035a018206ec5f90baa009c06e87c30f8a1f2c42f81fb0c06101c3274041825a03542ea805f14e62a14094832d00822a3425c800f151104b602f8eff01aa01440be80690bf2047c2ea810d004e1054358812d0c26052c0b08b030e9a101c3fe417d80a201a4094416f8baa2734301840510be2dfc598416d963e14945884161824e2d420a5cbb117821f0c58487cb120d04b62fc8b1d1646071c1988906824329fc5438bc11519035606a80fb80be3bfa06ac05f144a17e40138a4b14720f7c06a80fb14ba03f40968a5681f71dbc3b583c70826048414240d580be28942fc80271496014408680d50366297408f8a47080e1ff440c40d586920352034c5e900d10356361876f0446035420d83c720ca052420e40f9833a05ba028c05f0bfa0854013805101f217e480e83410366048c56a8ac915ba072481e8ad9115201f442280fb15a5048e2fc812d0366009c091885f0c06052c1968b1b0392165c5a3807d1675052e5a584fd0d4d04b60138a4b1472295452e84230392141452c807d14a504ae3eb8123159240f456e41238f8a1f5c21b8b1b207a2d2a07cc05f144a29cc80e8341150a0cb4546409582c22092045c59f07d90146028808b14ae2b5c04a8b45065a0d045a84095812a2d3407c8873167903e623a862e812b157c188408b8b26014609485f901f20144013860310be1f143eb8095163a295c56b83e1084e022c06787171562244c11587090e9e37043618b50812b04a42fc80f90c06217c3eb87c5004e407404a812314a904a602f80270256289204ac08b0129014602f80270b0a40740288129025617e4301885f0f8a0372095ca7f024e2a1a094d01d00a2161402f8a55144a17e4301885f0fae048e1a0835c81bb022c56b809597622b22045c43705162d140b28b1a80bf081410084190eda1c6c0b8808b04060374013810707fe025409684cb035607f40a5805f044e1e6c091903d1152181c0948597075104a681e88a90c0e0b9c1ce816d1661048e2fe85b703fe285a02fc4190eda07f4094812302fa05c402f81bf0cbe066c0b783350e661cac7b9846504e213ea02fc4190eda04b40fe8129024605f40b881db025605bc12c865f175e13ec02f85c5009504ae399812b1ee60074596414b804e0374101809508321db40b8812d03fa06ac2658129024605f4045876b0296128428a857d0f361c7c0ef82170ada2b1c37042178ab22fac7d786e083bf06ac01380dd0406025420c876d02e20ffc09681fd0116132c0a584a10f36089c094812302fa041c0ed801d066e0f6c36a86231ee60e0c00281df04aa085c2cb8232842f33a41a18d0c83bf35741a18e648297163c0a541ab804e03741018095025a04a4091817d02e20ffc045810708321db40ed81cd0b56167c0dc805f0cbe066c0b78519066a1ccc3958f7308a61a0c5d7855a80bf1db400e812b04b21c9c3908baf09f63a1402f85c5089a156c331805c829717dc1ac80270d6217fc42f87c50356052c3c68370812b) (ReplayFast.packedGroup 6 0x414063902880fb082c03e40b58b2a2afa03ec20d00fa0fe40078237093d01f65b78059158a0804007849f03c22d940d2800d17a62c1c4bd8b2116ae2d245458b3716821d1c1f186fd0bb6075c1938ead0e9a227c45287cb17b607d44018843062a0afc0c8818d204616d402183970f6205a42ca8bf480b30034503403781fe166a007c20b001e083402c400f841a003401b820b001e080403a400f801a281c007807d15b61fdc041c41704be0eac0758921061a1c9c16481b102bd01f600781f1082e0b0c1fc855f03b202d203ac00d166e0de4545400f841a003a02fc00d010501660068470804f0034590400f801e082c013403784162c82013c00d140e020c5904013801a020c4df827f13f5003e100820d041600345838a0715c600340078b07140e2a2c0098b4f0d4a2d2448285db0f9d004e0068b07140e2a2c2fd81d7153e00342c585d70a261bf439787d710da3a64297838702ba134c6018b48801f0034106820b15162d5c1bc86d3166d0036065800f004e0fcc01b8013001a0d14265400d801e1804007802706ae00dc2fe8a510019007e0c289b6801b01642e9801f0196071c007802706ae00dc27085f70b1e01d41998a8500be28941ab8a810196071c00780270dd200341e78765074629bc064826d049e37c40e78dd680eb26dc29289f480b3032c0e3800f004e0d5c01b84e10bfa01f406e401f8ebe003e065800f01d2132a007c0370202003c800810d05863fac02c84e10bee004c065835713d201d453f8b2302da163c25c8bd1139a217c1db87d701fa1d3c3a68b1d0d561bdc07c80cd1496017c1ba8b8b003e2c6c17182b4819b0fe406641018196071c00784e100b2003c065835713d201d436e8a7e80b313842fb80cb00b229042c785cd038e180c42e87cb01960d5c4f4812514fd03a642c800e81bb01d450486dd1519032e06e81710195037601b800f01962b1406e40b59e1a02d418640dd86ae3bfa065c0cb06ae00dc00780130392055a065c0cb001d035636386ac81970d5c0658b0910b20d5c0658b09082e00dc00980d503b207c41fc8f0d016a3aaa06ac357006e004c0ab80750972217c3e2858f14120ce42de8a5d03ca05842a580cf176604ca065c35700ea00dc00981570b1e28241998a8d04020d5c2c7803714120ccc54684b910be1f1419c8a5d02c2152c5a580410bd20aca03acb5900ea1a940d9408985fe280a03ecac5042901161ef8290803b00741724037801e3ffc10780cb0baa022403e812b0972217c3eb8037038e101c2c782f30a4a003c022869d01ba1314367407d811200dc02285f90196003c34e80dd02da2c8c03e83e901fa2c72044c20f008a003c01b82030166032c2ea869d14fe2a34095842b001a12e453783510722217c14085e7150900de1078089008a00dc20380450196049c2fc80b30baa003c06a8e9f0d3a037436b807d16a1037631c82c70dc21a540804037841e032c093800f1606022c582852503922bdc01b8b0881ab227c45487cb0c0e07ec3a984268113083c02280b30112080c54485a508c62a845ca8e8506fd0226007869d0406037200ec01d02f901160078fff041e0224065804502420354094855f01d22c62094c1c7080e17540bb8b4281ab032c0228089041e048406a85f903aa0f8457f840702521d1c74f8b2f113e22ac19387cb102a0bdc0fd4129808a083c5a140d58bf2104c06a81290a7a089c59486a3164904a60e384070baa04a40bbc2f30b1e04ac59341298dd22ca206ac12716862cf40e48227167d0226107804504062a0a022c00f1ffe083c2cb80cb0baa003c10180d5008a0ce4095808902521a740bb840711020bcc3244177819613b4430879110be165c0078a8d08520e641d88a8114de1c744eb404581aa165c06585d5024205dc02281c716222c8c20182f2808b17542fc860310be1f5c0938e9f16721b5c5a88b09080a14542cf89cd008a1cb20bbc59704060484065800f151a29fc74f88a902e621141bd813282431a7400740d588261ba4101800f01961a7406a800f0b2e1a7406585d50bf2180c42f87c50242071c591840705e50486209800f0196175421380cf0c720b1c3b686e105da196432540d5951a29fc09081c9044e2a22065c209001e080c1078a251ffe1a7452380d502ee292c065812a82ef297451285f90b7a072407e8a5900fa295a06acfff148e101c0bb8a5302e614c452a89cd0a0a043406a8501110a0bea0bbc5d102ee06ca0b9c6c717ba05ca065c58f001e1ba4215800d082628bc3728a4d0d16032a0bec51d095105de1448a5482df0f9c131414b8b0a160a02dc5e900b502262af808882570ce40444129867205da072c0e5058904762f682cc8223167432140f38eea0df206ac2f50d9902d61ea842480bf142482e87bc808316ac21f84a7084e057406780410c4e196c0c040418b56189c0cb85170e25009605a8004801f0d5c007401f8bf2102c301400f80be009c007802501aa2b545398ac90ba217e4079804113a61424302885f106e1f5c81e8add003e05e412380cf0ba20764095401f81e603540138ac900be29cc2fc802515aa01044e985090ba2181442f87d7207a2b7400f861881e7017c06a8a730bf2009456a85d1004e2b2456b84ef0082274c28483bd053e2b0c5208adc81ab003c02080d5022203cc2fc81290ba2)) (q (ReplayFast.packedGroup 6 0x146c0c1857e80bb06dc0e781c30396082400e805d00d21b0436d87b50f3611b431d869a80d30bb40a480ef159a11bc034853880bb2f14370800d0d5601740678309007202440de80e880bb1ad436080e503d60a8c81d803100ba20fc0c18fb080d3147481d815b07920baa015c0f5014a067c28e80a5013e07040a6903b02b607ac1e4824905dd00760b980f70166083c0a780690236082408f820302d2048c08c810d02f200ac093800d00c6082407583e90bbe02b4203874702620b44268812119ba3bdc00e8151024a00dc2fd85130c8e08d43e887d501f61f143c287f503c6079405f816301c61e8c26183970d420b04128830482fb027c058826e82f303dc36384f082ef12c4027843882eb0b64335400d801a079a0b6c00d0f050046006801082d300345144167801a2f4a0b0c00d10a1057e00689fa829700344f24147801a2852099c00d0b3104b60068b368257003450c4129801a2a42093c00d169d04960068b52824700345454121801a25ea08ec00d16ad04460068b48820b00344f84101801a277207fc00d15c903f60068ada81f7003455a40f9801a290a075c00d14b503a60068a5e81cf003453140dd801a26c2066c00d139d02d60068a1c815b00345834091801a2d6a03ec293050e367a03acdf51b8a09e471140658186051c5de4063801a08445ab405780ae28b406d8a3280af035c06c8a98806f003452d820300962b6c5838a8b03ce2d5c3a381d516a62c8402b8b3717a600da02bc00d160e296c101804b15b60af4545840703ce2d5c0ea8b5316423a7c19d88a51692210c1298b4f01f20146073901c809700345908b5300ea003459081e716ae1bf474f88a50f22104c3b687210e4e1c6c31c82a90dc2024434580cb0e7d00de38e819309ed00861068003801a01f4007849f00ae000c0e181b70396012c010803700a2018c48a8b2b19be39ec06484991ce5018e007849f000606dc01080370e2a06847d94051801a11d434a8699048a0ed41b58051122a2cac6b58d9519be3724146832080a31c540d0884b09461602010c00d0096000c0e58057006e018c010871516560142010c037000606dc02b800f093e17b428a80210afd018e00181cb00ae003c5e2849e80a339fc66f8e7b093a032201bc04b000606dc007849f01f6404c031884b00a2015401b4063809612cc809865b00060ff42f981b700ae003c24f81d920ca371c066404b800606dc0e1805700fa003c24f876f00c6012c5b283b5054a1a5c05784171e1a0c34165818280c717b448a85150fa63ec2025c00d00961dbc00181cb00ae1c5459580c900c6019466c84971999019624e84991cd1018e66a8e7509363992025c00f093e000c02b81b70f3500e61bb814b00721ddc2478e3c8073126c0d1400380ae01f4007849f03c2037401c81b50382000c02580cb015602dc03182d70b35018e0068715165635ac73d8d950e7a39fc23d82a71b92059c6fc404b800600e40da80dd00ae003c24f81d90096245442586611ee21c4c2c0862d0fc5012e006806280070034007849f00ca00e402b800f093e02b400185ed0a2a012c091859a8007003406e803900fa1c54595800308f61b6c0754003801a00e406e87151656015c71081c11aaa02b4007849f00fa388c07487250e5238a4334800303de3e546ea8da904fa02d455c4003801a388c13a80ab0006381421d8ff701d7074456d40ad801e127c06e8039038206d403e80b7015a090c075811d0d5d03ae0068715165601846d44039801a003c24f803900cb2d945e94039807201f47c180ae80c71c542a74039801a037402b800f093e00e40318065122a2cac7108cb51c2e12640a28a0e80cb076438a81a102f2212c780876d078e1bca031c039001e127c06e805700fa018c03287150bda14543e980e99e1a02ba032c00d122a2cac7108cb51c4612745a04063801a07a40bc8715165633f47108cb51c461274074403981ba015c100807d001e127c01c81a900c61b6c348834d0349018e006800f00fa015c06e8039035e127c03180eb122a2cac7108cb51c4609046aa82f51e1a01941c58dd481d7003c24f81af01ba1c542f6811080c700340d481a700c61c5459586c91c46388425d85790e6238aa031c84b023a10ec3c78f0d056e11a476e4039801a11d40e9817503d205e438a8b2b19fa32d46c0806301d2388c36d86990fda389401c8da881d303a413a82951f7636a2074cd691f3621c471486690c9a32846d4843b1c0903760078635093d03361c6905b0d7101860068adb180a2c8202bc00d00fa003c24f859f039e07340e2805700c21c5459580dd0862033471640dd801a167c59587150b4a03745e980c90196392c66f847d1cbe15c407580ae81bb00342cf8b2b0e2a1614322406180ae003c24f859f0be60ff42598dc700c103366b5812d067a2c8202bc05700fa01fa065c00d16420e8455a407f801a18ac02c4057839a06e40e7800f093e167c03e807f001a0e3c5e9849f00ae0aec34b86db0da21c3a02bc00d05ea015c21d87151656360465a8e051c523c34031861b0ae22224707882f08fa3ee2057c00d104e016203fc1cd039e003c24f859f040201f405782b105761a045b2807e819300345a0407f904601fc76e40af801a015c38a8b2b16ca2f4c65a80af19fa04fc50340af83b207b40578053117e) (ReplayFast.packedGroup 6 0x30e09e813502ed020606a80a50e46027c82186d880b70b0c187830d10fa1112029c05b02620354106803f010215cc0838f5b00aa014c09c80a500721e7414e80d5014a04c401f805b041a020409c81070ae63d6c029805500721e7406186110ca60452061c0a500721b6c14e40818262016c09c80d5014a178c04080551de60c4c36d8038810304c402d80d5014a00fc06180810ea9030e2f1813901863da4018845501ce147c28c87550d6e11cc01c862104f504e6024892e80b70354106813100b6012405c810300f61c62087c10f027234c409b8d2c827304340a48d28821f34bc69581411a6d016e06a8171041a029401f8191027a04e40988299203a040c0c98039196e0f5c0908c35197e043c44a867f032a016c0648b00832b3e5c110419380aa3a3a0c8c0a503220514697809d0296046c6938d29204234c20c8c0a51926324409b80f9021a323c6469021192906366708ce502d2339a0bbccff1a1205a46834171842603561ab8002814b02942d685ab02621694007835702ae04c406d802701d6159409340a586ae0292007c00f093d029600185a9039a183c052820d007e04c405380f3015f15cc5e540a5a086000a034c77f00d101fe3098fe700fd000e098803f000501fe09890430481016e0988176807f081c02d82050262036c0138201015e03ac01f81570aca049c0b8811d014a0354088405b840e04c406d8045040a01fc2b3801310b2009c02d80ea80ff081442c807e831703c42be418784260162094c129150d06162d086368253084c09441818d7a02b2045c6f70dfe1bec4f4808b00c505fe51280d9150905f602780dc82f705ec0be8e39024239920bec137023e39020bdce571c5e03e472841799c8e03e473a417796060c6c501417388ea1a3a099c475026505b623a845e813b124c04e4169892202720b3c507013905962ca809c82bf123c04e415d891a02720adc4350139054624c809c829f164404e414d891202720a5c48701390526242809c828f120c04e41418902027209bc47f013904ae23e809c824311e404e411f88ee027208dc49d0139044e24d809c821b125c04e40ef8d1a027203fc13100fd01ae03580ee804304c4010406380c62822080c65702ed01a603481008117022c080404584120112020c339008103ce19f80f281bf357c06f8ce881f3122c04e40e783ba039a049c577012500be07c802e816b32640a18c7a80bf320c05a808700be0274106859501ad02d605a860f179502d6641805f8262017c02280b482172abc18e8ad4807300e425f809c820b136c1394101801a036a07fcbfd0add03e60a2813f19ed027e25e809f013903de0468cf509ae33da06dc05f00b10326219809c80b3036c02c409d86ae03dc1ab8131013a032207bc0c9042608444ff40f58626113a078c5bf0c21038e0b286df0225035e0728a6101ae2b8206fc4dd09b6355a04ec09d06a90376229855108a1034e02f80d281b7082c069c35701c60852066cbb11d520e1a060c16d022102fe312869a80a3014408e404584160082009c357002604c40228002816b04c405f404582e20d5c08e401380260474009820f0169004e006815f01a60114169869f01ba04ac06d877b001a1a7c09586b30d8a1a24169820509f20fc41d786cb0e0a004c20f81f307a20aa4117846d111901160068101008a04dc060800d02960c5c0664045801a040427c814707e21dec0af810504160f7c06e80f1019a08ac022812b0bd61d7437b80df204503c61d9867881b70bfc08240d3801a016205fc0e501b603fa001c05f000502ce02f80ce814b0fa402f80d3176a009a04fc09f0166029405f8cc081cf178c0dd40df8282201206dc0db028e037c06e40db81b6035c073408f90d6023a077c675060503a6349866681cb036406d803481c7081402c403f840e081401f40cf804e03ac09682ff024d012e088800d0096018a01fc03f0406016201fc20100be009c07581db0216058474f8bc11152049c303803f0f7a044205fc0b30902334a059c09f014a125c23f8cc2814b126c24c83ba813f158c49a849d090e393a048cdd504fa01d2046ce011c2a136467d408b8bca1d82034c5e50a6500d651c821301f1002e2f18ef28003002c01a83d9079a0004355819480bb1e24194405b919603f2001c00304290146088804b81fa0cb4075402b80b6014200ecfff00560fcc1048203041e017400e800d024603ac03180ad074a101c02587d100d214f41958413024a1db42fd872703f2062c0bd817d01163f1442086eb024d022e1f48339043a110c291832e80d30174107802b041203ac00e804b0fa2003403183e9074a3ffc056820302460394096861f024a056407a808b1152181c0f281e3019e057407880fb04d6093c15180690061022e107801d001a018c10480eb005601747e288410c2a049c37b86ab02fe022c2cf81f68097003421480628057083c013800d00c608240758bc1024e1d1c1f4801d02221774101812300ba03947ff804b16ca02b4015859f025a059c0468819064e062c0fa889e811b1454318405d841e3ffc104805d006e0e9c1cc8203076203ec0568123025a04940c9871d011a20343c9861e80d30fcc11e853505d20f443b586db0f16367414d8c9c80bb06dc0e7805d00d21ed423684630dc20aac7b640698f6a1ad4360846d0c52))) (q (q (ReplayFast.packedGroup 6 0x8640148bbd00ca03d405d8d270312355c021852d036a1f6c0038d82802b00d4370400180a6026401a809b0002039c435808500ea01543d64001811200e433f80530d362d9401a8001064a31041618822800300d401c867f00a61a6c022815916ca0224046808f04720ec404d846f000200c4266809f03a6005402b80912009015e07183b900ad027e23780010aee172c048c075004d023e1d882b1104609840018107124a0e52044c0390cfe014c34d83b1013602fc0ac80990dea02ac05080b1000200c426681c1036a0d944328711206a1bba029c6550cb2014c13380d680a7026c041807d0b86023406786970cb2195401a81c304762a5c1a582408073026c01c8053101206dc3da40538072026401a809b017e020c03e80e901e217042bd81b710ca060c1e586a88073026c0d787b4806b026c01c81c1011e024c0da80bf00a60d5c04686ab008a024436d807d015e038c07885c110ca1bd425584ff06ca2d94032809f006a26a404489f4806b00d4052839d1666033452640a5873a2ce201ac0350a86050c07c8cf4813f2c8c4f48b1b0c262a4c52540938a2a03aa048c0830dc9017602e8179021a0574720408f8072026c027865d014a0106041807c8073026c0298039011e024404f80410126026604180c28127026c41f8ff701261512048c6db018602bc373408f8072026c5e386db09462ebc03e4039813600e436d80db004d014e04d81b70f3606dc0e181cb0136023c020809f007202fc02980911f66145405a80990d061c1c3438f0080a700e4020809f107e21dc2718052811f026c0e586db018602bc047802681ef03dc686813f199903de0a28143191103d608380c50c11002e5588b4d073e2d9459940038016000a079c17d000503c60c5800281df061400140eb9a86000a074c0f10005039e07a800281bb037400140e3895a000a070c36f0005036e3be800281af0d5400140d581e6000a069c7a10005033e821800281970fbc00140c3844a000a060c18f000502fe31b8002816b14dc00140b3852e000a057c313000502b62818002814b3d7c001409d8b52000a04dc5a3000502462f08002811b084400140878b5a000a041c775000501fe103800280fb184400140758c1a000a02fc60b000501662f1800280a305945a2403f8c1e000a015cee700050076001860f013d000e01f80d500b2000c01581e101aa016402f820f003a014201fc045007d01b60948be70451018628e857c805b0ae4016405b80b601f403a405d9cd238e40b48e6480af1b6c15c80e8809738340808dfa808b082402b404180820114627811b16e901160a8810d16f501060208b76807b00f4025402186ae2802009c9c90192272a006c4f3075a13c482d84c70aba15f2001c357001a049409380210246004c1048357007e000c7e2806d0259004e009841302c21daa006c00d16ca004a006c04500ba003401f405d80ba0d5c02281e101a6414400e8159000603f47e288a90c0e08a406086bd203a1d540c0811910460c5c0188c0701f501761ab8126808b0d5c02e80450005017602280ce80430d5c10180db00b2008400180b300b1016e0488da880af083406d80448097015c71d4047808e10f2020cc4d0226316201ec03d023e051c65e403d998a057c7184037811a041407b4027804e3914733815f19ad009e0138e3b02a232f2013c0f9013a3342006c20901b5000e001803d007e00345b28036801b003408e80271d3e22a430388a50f22210c401889f0f961bf42ef83e90406048c4488083024a032c07d85fb04a6049c7ff80fd00c20d1c1e183bf02de044402081f901de087a01ec03d1ffe1af4025403d8406048c05684070a7a04942fd8339001a04741b5803f00b6007407e82bd007a1f4451d403d87d21d1c0ea87c50fae0f14535822910823f1401e815502d61be402e405b8222003400e805a80bf003402c405b81fa0474196803e8007000c02c403f81d6083c01f405799a204ac729403f81aa016201ace11028633e2017c0d5014a0fbc0178035007e0354106813120861dd4057402f81aa029401787750c221b942558bae80a711b407f4035814e1dd406a402f80a605c406a803f026200bc02f803502ce015c03d867f1f123b9c0858633017e0aa202bc13101ce140201ac05f039600bc02980d502e208340988057204201ec6d6804d0cfe40e4773869b032a195432986331012009403f80351a1a358407180d680af00bc02f87b90396014c06a8171041a029401f8131010e026c1cd8d070aaa2e34773805b00ad026e0528131036a1ed40a78156810f04c4027845d010324bc38c405f805e014c0b880d5014a04c404080870136017c65f8121196e195c34d867d199e15843cb815680bf0b8481086b70cfe065434d8ee70c66017a04dc13f013a052c67f90211a0902060a28143190a04dc07c8c81204231fa017c053014a0204061802f01360514642810d190d026e6838c8302363422017c171014a050c09f8cc7194e18746658cc904361cf401781b703860ed464d80b5067201bc0a9803d01c21fa4776809b0725030e02980d5014a00fc098810f00f602e402780c3022a06340a18d27073605a469841158262039a087c053014a04c409a810f125e013c08a4135827a04d46838d050292342208ac05301aa029401f81310186043c073d0431719) (ReplayFast.packedGroup 6 0xc0da809b011a004c7f0802b00c2028c0048007000a15f428d85c702021604005846717120e2416484e90e7a1cec72c400b8e7a376a004c003011a0004009804f038200a42af809b038206d4001808d0002004c7f08101000a001c005800d00c201141ab80a3006a02ec0088deb1ae637a431f80710cda00240b6882f10e20e7c0b940118e7a377c6ba80110ce637ca008c15300e200242958829105a213c099839f121a28bc0b18392801b351c39e8d488017001c0da809b011a000400180130afa146c2e385811fc20404030804f0382157c01d807908ce2e241c480b900620dac16480bb09d2002c39e855f001a1cec6b3400d801a1cec6e2400d801a1cec6c8400b8016362c6b18dbf001b01c40a980108017002c39c8d64801719b400487391b1d0026038800a800f001400181b50136023400080131fc204040e581c10abe001c0068dd11aa235f47058e1b08ce054c038866d06d60022006c09b036a023400080030026018400380a3017600142be85c71fc204042c08431039607042af800d0096374c6a98d7f0076119c0a980711b4e0dac008cf8b0432010c00b400d813606d404680010006004c0308007014600142be851b0b8e16047f081cb001a37342338b8907120b2427487371c1d003604d81b5011a00040018013000e00d403080a3000a15f42e385c50b7e16047f081cb0382157c336800d08ce0dac00883530e6e385c6c08d550a5601c474a40118d0a1104016400d9ae2373c03887371baa0d4c2688010800f001400181b50136023400080131fc204040e58b6508ce37446e681491ba500160da809b011a000400180131fc204040e58005000e008c00681370292384a006c023000e19ec0398005043606d404d808d0002000c009857d0b7e3f8408080610b02072c0e0855f014605b401a8829105a213c0998015001a35fa00ac55f0cf601cc0b6882f10e209340808737002a0d4c3388e4900b618f40b9401580e61344220801500223daa006c0bb0202354c0a985290726388c0218353001a00946d34023800e19ec0398005036a026c04680010006157c015816d10621ecc39d873d08b6004c7f081010b02008c6c8402b800602340008013009e07040144007800602340008013009e07040038029810203ca003c007000a000c0da809b011a00040098fe1020201840e080a3006a00a439e8d86805302ec10d857d0b7e3f84080855f00de0db439e8d5b02a63e2c3dd873b072639640218353001a36bc012c0ed0969001e00281b5013602340008003002616047f0804f0862072c0e08d4d1af2012c00387371c1e008e330801581de3b1a003ccdd1d1a368c707827d0275001604680010006004c0da81cb0382026c00280071c15004e027807b094a02e2003c04f0abe001c05c807700f604047468e550e72395a003c4a5095e36142ab8d58800b000c0278001036a072c0e0809b0abe1164039867b1fc204040028d7d1b160a1c003816d006a20bc6c688710c7e05ca003c09b08b23f841ab8cdd1d1a04241b28aa2800b000c0da809b08b23f84080867b00e607042af800508c20db4126882d10620da43d9819904b6054c3374005800606d404d84591fc2040433d80730396157c70d800502da00d44178e1d10e218fc1418172800b040470d81411c21000e04d81b50002001401a879b00062d940468045000e2ef4204802f0041002e0a980099f4205b2002c001036a072c0e0808d001201ec00a8b65009a02e43918033009200140058cf51a9635dc6d08dcb02a6086403780131a4202f41c987e91c0609dc0354013811a00240008015000a002c0e581b51aee2d943918dcb0abe01fc0e08d4b00260dcc7038c170aea01d4704401380de01346d0821902a601ec05c804919ea00cc7c587bb0f820e4c3f780bd1a422e3417a8e030cea0972005c3570382000404d8093002a157c0b2800a800b008c00a80f9011a002403d8001017201245b28723009a026c0e08093036a01140158035000a004c69f8d4501be0db413c8aa8802703e4293833d002633cc0ba8de0802709e40098abb155628d406c836d19d5008e00a80f9011a002403d8001017201245b28723009a026c0e08093036a072c022802b006a00146e78cf7006e353c6bd8e150432194403780210a4e0b6453080470462034404a401588c600260da809b0f69001e00d802301710006000809b0195000604d81c1016e02ac06e80930012001c1ab8051013602dc00480bf038202ac06e8093000e00d45b281b503960d5c00a80010dc1005638a861300ba38846b28d8f055a0a9c6e18def067a0db458a4009806a026c0e080b70156037404981cb008a0d5c0468021001202fc00a8409020e08fc38a89ef1c82135c73b40158136024c00a40098136070404980b706ae02340048e33002b05945014009800e02dc06480b1030e280a003c0b709a21f7405880ab04ea00d4022809b02ce005415682af054e002400282190072056c064802505a20a84176806700522ef403280c5018e03d43ed80bb05d60c2c0c483fb00a6348c6a781b5000e35ea029c0531a5e37746ae833d05f22bca029c7350e761c547398e7102f601d48024025816e011401a8275015602c426887dd02ce005415682af00720324083802502e22b5a01cc4d11bfa00e467f82ed01c900e671b800505aa)) (q (ReplayFast.packedGroup 4 0x1f1c04b88430a5e02a426b8d06800f08a43e388430f86177c3a385130df6162c4098b7d012d00060008357011a055a002c08d000a0d5c031800700420004007800306ae26a4041807f018226dc50185fb0a26002c3e8808b0011002e070801e80130fa40ea85db0f8a1f5c43681e509aa1d42002c003010e02fa001c0010006034a000c09b000a00240058059015e000404c800d0022015427280ed010a139c00e846f00610046005803501590036004800b00b200d402287ad011a2c4c80e400b8012001404c809b010601fc0468451019e0994059400981360004002802700ea026c0204005859e00040438aa1000a1a5404c807f011a128c22b801b00321404067812e800b00045e34003800e026c046835700be00fc0e281cf039a003c043809d00061124004800b112a1adc33f801902060014070876b079e0f1c1b1800d01ee185a002c69d05b600141258116801b029c4f7400b807e1b92004c007010e026c04e81cd007e000c3b280e11e09000e01e886b0005001e065809d010e023406a400580d2154a001c007000600140a38cda800f39ac729814d19a100160a080039cb6044c6624001813602340da80010006004c7f085810afa01842e3851b000a001c004802b0146002c6ec84af08ce2e241c482c90e7213a472b400b8002) (q (ReplayFast.packedGroup 2 0x240008003010603041ab8045000a295c13f80e11499001600085fb03ae000c04180c1019e01fc002835700160364003806d1605002e00180830182021c065800106ae2d1413f900316610026000807f0006020c06081290a26021c03e85cd0b82033c0658357000a0114098817f144a2a1411486fb0b16) (ReplayFast.packedGroup 1 0x1fc0018357010e02fc0028a8d0002001400180830182021c05f835716a209fc0708b38800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32039 : (runProg 6 (evenMask 217) (s32039,get4 s32039 0) p32039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h32 h60 h64 h76 h80 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z804 76) 80),(R Z4850 u32 32),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1553,Z6406,Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z7692,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z995 24),(R Z5247 u32 32),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z6722,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z7844 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z4247,Z294,Z294⟩,⟨Z1161,(R Z5533 u32 32),Z1161,Z1161⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),Z6994,(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,Z2965⟩,⟨⟨Z502,(R Z4536 u32 32),Z502,Z502⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨(R Z2240 u111 111),Z7350,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5058,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6518 u119 119),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z7715,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3874,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1019,Z5334,Z1019,Z1019⟩,⟨Z1846,(R Z6798 u104 104),Z1846,Z1846⟩,(R u49 Z2693 49)⟩,⟨⟨Z340,Z4316,Z340,Z340⟩,⟨(R (R (R u24 Z1225 24) u32 32) u56 56),(R Z5603 u32 32),(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R (R u24 Z1225 24) u32 32) u56 56)⟩,⟨Z2133,Z7118,Z2133,Z2133⟩,(R u127 Z3038 127)⟩,⟨⟨(R u76 Z543 76),Z4751,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u60 Z1428 60),Z6090,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,Z7512,Z2273,Z2273⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z5096,Z929,Z929⟩,⟨Z1750,(R Z6570 u104 104),Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z7751,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3998,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),Z5418,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,(R u120 Z2773 120)⟩,⟨⟨Z366,(R Z4378 u32 32),Z366,Z366⟩,⟨Z1323,(R Z5712 u32 32),Z1323,Z1323⟩,⟨Z2173,Z7181,Z2173,Z2173⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4782,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1476 29),Z6182,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z7547,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,Z5158,Z968,Z968⟩,⟨(R Z1791 u39 39),(R Z6651 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),(R Z7797 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z269,(R Z4146 u32 32),Z269,Z269⟩,⟨Z1131,Z5474,Z1131,Z1131⟩,⟨Z1948,Z6891,Z1948,Z1948⟩,(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z476,Z4474,Z476,Z476⟩,⟨Z1355,Z5845,Z1355,Z1355⟩,⟨Z2197,(R Z7269 u104 104),Z2197,Z2197⟩,(R Z3209 u125 125)⟩,⟨⟨Z671,Z4813,Z671,Z671⟩,⟨(R u29 Z1506 29),Z6350,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),(R Z7607 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z814 76) 80),(R Z4857 u32 32),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1580 93),Z6422,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7696 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z139,Z3824,Z139,Z139⟩,⟨Z999,(R Z5262 u32 32),Z999,Z999⟩,⟨Z1828,Z6728,Z1828,Z1828⟩,(R Z2626 u119 119)⟩,⟨⟨Z298,Z4258,Z298,Z298⟩,⟨Z1191,(R Z5540 u32 32),Z1191,Z1191⟩,⟨Z2045,(R Z7010 u104 104),Z2045,Z2045⟩,Z2989⟩,⟨⟨Z510,Z4562,Z510,Z510⟩,⟨Z1404,Z6034,Z1404,Z1404⟩,⟨Z2244,(R Z7374 u104 104),Z2244,Z2244⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5068,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7727 u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z1029,Z5354,Z1029,Z1029⟩,⟨Z1853,Z6811,Z1853,Z1853⟩,(R (R Z2731 u119 119) u125 125)⟩,⟨⟨(R u103 Z344 103),(R Z4327 u32 32),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1278,Z5615,Z1278,Z1278⟩,⟨Z2152,(R Z7137 u104 104),Z2152,Z2152⟩,(R u127 Z3044 127)⟩,⟨⟨(R u76 Z548 76),(R Z4757 u32 32),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1445 76),Z6106,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2281 76),Z7519,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5110,Z933,Z933⟩,⟨Z1754,(R Z6586 u119 119),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7761,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z5432 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z6857 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2777⟩,⟨⟨(R u80 Z381 80),Z4388,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1330,(R Z5720 u32 32),Z1330,Z1330⟩,⟨Z2178,Z7221,Z2178,Z2178⟩,Z3158⟩,⟨⟨(R u76 Z606 76),Z4790,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1485 93),Z6210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z7565 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z5176,Z979,Z979⟩,⟨Z1799,Z6666,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z7805 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z4155,Z281,Z281⟩,⟨(R Z1142 u88 88),Z5488,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R Z6909 u104 104),Z1968,Z1968⟩,Z2893⟩,⟨⟨(R Z481 u12 12),(R Z4515 u32 32),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1359,Z5966,Z1359,Z1359⟩,⟨Z2210,Z7285,Z2210,Z2210⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u80 Z708 80),(R Z4827 u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),(R Z6369 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z7612,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4866,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1591 93),(R Z6434 u119 119),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z7705 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z1003,Z5293,Z1003,Z1003⟩,⟨Z1832,(R Z6740 u104 104),Z1832,Z1832⟩,(R u120 Z2660 120)⟩,⟨⟨Z314,(R Z4271 u32 32),Z314,Z314⟩,⟨(R (R Z1198 u88 88) u119 119),(R Z5587 u32 32),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2083,Z7017,Z2083,Z2083⟩,(R Z2993 u124 124)⟩,⟨⟨Z529,Z4599,Z529,Z529⟩,⟨Z1409,Z6058,Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z7385,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z5078,Z907,Z907⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R Z7740 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3978,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1036 u88 88),(R Z5366 u32 32),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,Z6832,Z1860,Z1860⟩,(R u120 Z2762 120)⟩,⟨⟨Z353,Z4334,Z353,Z353⟩,⟨(R u93 Z1292 93),(R Z5654 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z7146 u104 104),Z2158,Z2158⟩,(R u60 Z3060 60)⟩,⟨⟨(R u76 Z593 76),Z4763,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1453 76),Z6130,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2297 45),(R Z7539 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,Z5133,Z942,Z942⟩,⟨Z1760,(R Z6610 u104 104),Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z7773 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z4021,Z249,Z249⟩,⟨Z1095,(R Z5443 u32 32),Z1095,Z1095⟩,⟨Z1924,(R (R Z6862 u64 64) u104 104),Z1924,Z1924⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z406,(R Z4426 u32 32),Z406,Z406⟩,⟨Z1346,(R Z5736 u32 32),Z1346,Z1346⟩,⟨Z2182,Z7241,Z2182,Z2182⟩,Z3183⟩,⟨⟨(R u76 Z611 76),Z4800,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1490 93),(R Z6230 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z7581,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,Z5199,Z986,Z986⟩,⟨(R u103 Z1810 103),(R Z6690 u119 119),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),(R Z7815 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z286,Z4171,Z286,Z286⟩,⟨Z1146,Z5512,Z1146,Z1146⟩,⟨(R Z1973 u104 104),(R Z6958 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z491,(R Z4526 u32 32),Z491,Z491⟩,⟨Z1370,Z5990,Z1370,Z1370⟩,⟨Z2223,Z7321,Z2223,Z2223⟩,(R u127 Z3293 127)⟩,⟨⟨Z722,Z4833,Z722,Z722⟩,⟨(R u93 Z1530 93),Z6378,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),(R Z7617 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4884,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6502 u104 104),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2494 49),(R (R Z7711 u64 64) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3864,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1007 24),Z5318,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1836,(R Z6756 u104 104),Z1836,Z1836⟩,(R u120 Z2673 120)⟩,⟨⟨(R u103 Z330 103),Z4290,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1204 24),(R Z5598 u32 32),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2116 109),Z7066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z536 u12 12),Z4667,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1413,Z6074,Z1413,Z1413⟩,⟨(R Z2264 u12 12),(R Z7493 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R Z5091 u32 32),Z923,Z923⟩,⟨Z1735,Z6562,Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R Z7745 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3991,Z190,Z190⟩,⟨(R Z1040 u88 88),Z5377,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1867 u104 104),Z6841,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2769⟩,⟨⟨(R u24 Z359 24),Z4350,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,(R Z5661 u32 32),Z1307,Z1307⟩,⟨Z2165,Z7155,Z2165,Z2165⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4774,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1469 29),Z6146,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R Z7543 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R Z5142 u32 32),Z959,Z959⟩,⟨Z1765,Z6630,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7784,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z4123,Z262,Z262⟩,⟨Z1114,(R Z5458 u32 32),Z1114,Z1114⟩,⟨Z1937,Z6871,Z1937,Z1937⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨(R u65 Z441 65),Z4463,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5759,Z1350,Z1350⟩,⟨Z2186,Z7258,Z2186,Z2186⟩,(R Z3205 u125 125)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4806,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z6262 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z7598,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5220,Z991,Z991⟩,⟨Z1820,Z6713,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z7825,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,(R Z4210 u32 32),Z290,Z290⟩,⟨(R u24 Z1154 24),Z5522,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2016 103),Z6985,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u76 Z498 76),(R Z4531 u32 32),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,Z6003,Z1383,Z1383⟩,⟨Z2235,Z7344,Z2235,Z2235⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z747 u16 16),Z4842,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z6390,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z7631 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z808 76) 80),(R Z4852 u32 32),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1564 29),Z6410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7693 u119 119),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z996 24),(R Z5258 u32 32),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R Z6723 u104 104),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z7846,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z295,Z4254,Z295,Z295⟩,⟨Z1167,(R Z5535 u32 32),Z1167,Z1167⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z6996,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z2978⟩,⟨⟨Z503,(R Z4546 u32 32),Z503,Z503⟩,⟨Z1395,Z6022,Z1395,Z1395⟩,⟨(R Z2241 u111 111),(R Z7354 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5059,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6530 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z7720,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3875,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1023,(R Z5341 u32 32),Z1023,Z1023⟩,⟨Z1847,Z6799,Z1847,Z1847⟩,(R u113 Z2713 113)⟩,⟨⟨(R u103 Z341 103),Z4318,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),(R Z5606 u32 32),(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,⟨Z2136,(R Z7120 u104 104),Z2136,Z2136⟩,Z3041⟩,⟨⟨(R u76 Z544 76),Z4752,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1440,Z6094,Z1440,Z1440⟩,⟨(R u76 Z2275 76),Z7513,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z5097,Z930,Z930⟩,⟨Z1751,Z6575,Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z7752,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4003,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z5420 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),Z6850,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u120 Z2774 120)⟩,⟨⟨(R u24 Z369 24),(R Z4379 u32 32),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R Z5715 u32 32),Z1327,Z1327⟩,⟨Z2174,(R Z7207 u104 104),Z2174,Z2174⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4786,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1477 29),Z6190,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z7549,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5160,Z969,Z969⟩,⟨(R u103 Z1796 103),Z6654,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),(R Z7798 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,(R Z4147 u32 32),Z270,Z270⟩,⟨Z1138,Z5475,Z1138,Z1138⟩,⟨Z1956,(R Z6893 u104 104),Z1956,Z1956⟩,(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z477,Z4479,Z477,Z477⟩,⟨Z1356,Z5954,Z1356,Z1356⟩,⟨Z2198,Z7272,Z2198,Z2198⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z694 u16 16),(R Z4815 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z6358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R (R Z7608 u104 104) u119 119),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4859,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1581 93),Z6423,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),Z7698,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R u24 Z1000 24),(R Z5263 u32 32),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1829,(R Z6730 u64 64),Z1829,Z1829⟩,Z2628⟩,⟨⟨Z299,Z4266,Z299,Z299⟩,⟨(R Z1195 u88 88),Z5542,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R Z7011 u104 104),Z2048,Z2048⟩,Z2990⟩,⟨⟨Z512,Z4582,Z512,Z512⟩,⟨Z1406,Z6038,Z1406,Z1406⟩,⟨(R u60 Z2245 60),Z7377,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5071,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z7730,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3879,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1030,Z5356,Z1030,Z1030⟩,⟨Z1854,Z6812,Z1854,Z1854⟩,Z2734⟩,⟨⟨(R u103 Z345 103),Z4330,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2154,Z7138,Z2154,Z2154⟩,(R Z3049 u124 124)⟩,⟨⟨Z555,Z4758,Z555,Z555⟩,⟨(R u76 Z1447 76),Z6114,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2283 76),(R Z7523 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R Z5116 u32 32),Z934,Z934⟩,⟨Z1756,(R Z6599 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7767 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6859 u104 104) u119 119),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2778⟩,⟨⟨(R u80 Z384 80),Z4399,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1335,(R Z5723 u32 32),Z1335,Z1335⟩,⟨Z2179,Z7238,Z2179,Z2179⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4792,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1486 93),Z6214,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7578,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z983,Z5178,Z983,Z983⟩,⟨Z1800,(R Z6674 u119 119),Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z4163,Z282,Z282⟩,⟨(R Z1143 u88 88),Z5509,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R Z6924 u104 104),Z1969,Z1969⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z483 u12 12),(R Z4517 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1360,Z5974,Z1360,Z1360⟩,⟨Z2211,(R Z7291 u64 64),Z2211,Z2211⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩,⟨⟨(R u80 Z711 80),Z4828,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),(R Z6370 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z7613,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4870,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6438,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2490 49),(R Z7706 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3860,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,Z5313,Z1004,Z1004⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,(R u120 Z2661 120)⟩,⟨⟨Z321,Z4273,Z321,Z321⟩,⟨(R (R Z1199 u88 88) u119 119),Z5588,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u45 Z2084 45),Z7029,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2994 u124 124)⟩,⟨⟨Z531,Z4603,Z531,Z531⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z7390,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z908,Z5079,Z908,Z908⟩,⟨Z1723,Z6550,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R Z7741 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3983,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1037 u88 88),(R Z5367 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,Z6833,Z1864,Z1864⟩,(R u120 Z2763 120)⟩,⟨⟨Z354,Z4335,Z354,Z354⟩,⟨(R u93 Z1293 93),(R Z5656 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R Z7148 u104 104) u119 119),Z2159,Z2159⟩,(R u60 Z3061 60)⟩,⟨⟨(R u76 Z594 76),Z4766,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1456 76),Z6134,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2298 45),(R Z7540 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,(R Z5138 u32 32),Z953,Z953⟩,⟨Z1761,(R (R Z6614 u104 104) u119 119),Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z4027,Z255,Z255⟩,⟨(R u24 Z1107 24),(R Z5454 u32 32),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1930,Z6863,Z1930,Z1930⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R u1 Z408 1),(R Z4427 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5738 u32 32),Z1347,Z1347⟩,⟨Z2183,Z7242,Z2183,Z2183⟩,Z3195⟩,⟨⟨(R u76 Z615 76),(R Z4802 u32 32),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1491 93),Z6238,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z7582,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R Z5211 u32 32),Z988,Z988⟩,⟨Z1815,(R Z6694 u119 119),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z7816 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z287,Z4183,Z287,Z287⟩,⟨(R Z1147 u88 88),Z5514,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6963 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,(R Z4527 u32 32),Z495,Z495⟩,⟨Z1380,Z5994,Z1380,Z1380⟩,⟨Z2224,Z7325,Z2224,Z2224⟩,(R u127 Z3294 127)⟩,⟨⟨Z724,Z4836,Z724,Z724⟩,⟨(R u93 Z1531 93),Z6379,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z7619 u119 119),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4887,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),Z6506,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2495 49),Z7712,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3866,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1008 24),(R Z5329 u32 32),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,(R Z6771 u104 104),Z1837,Z1837⟩,(R Z2678 u124 124)⟩,⟨⟨(R u103 Z333 103),Z4294,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1207 24),(R Z5599 u32 32),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),(R Z7087 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨(R u76 Z539 76),Z4687,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1415,Z6078,Z1415,Z1415⟩,⟨Z2269,Z7494,Z2269,Z2269⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z5092,Z924,Z924⟩,⟨Z1736,(R Z6565 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3992,Z194,Z194⟩,⟨(R Z1041 u88 88),Z5383,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1868,Z6842,Z1868,Z1868⟩,Z2770⟩,⟨⟨Z360,Z4362,Z360,Z360⟩,⟨Z1316,(R Z5708 u32 32),Z1316,Z1316⟩,⟨Z2170,Z7165,Z2170,Z2170⟩,(R u60 Z3068 60)⟩,⟨⟨(R u76 Z599 76),Z4775,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1471 29),Z6150,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2307 45),(R Z7544 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z5143 u32 32),Z960,Z960⟩,⟨(R Z1787 u39 39),Z6634,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),(R Z7786 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4126,Z263,Z263⟩,⟨Z1120,(R Z5459 u32 32),Z1120,Z1120⟩,⟨Z1940,(R Z6873 u64 64),Z1940,Z1940⟩,(R u120 Z2877 120)⟩,⟨⟨Z455,(R Z4469 u32 32),Z455,Z455⟩,⟨Z1352,Z5781,Z1352,Z1352⟩,⟨Z2187,Z7259,Z2187,Z2187⟩,(R Z3206 u125 125)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4807,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6270,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2337 45),Z7599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5222,Z992,Z992⟩,⟨Z1821,Z6714,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z7831 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,(R Z4211 u32 32),Z291,Z291⟩,⟨(R u24 Z1155 24),Z5523,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),Z6987,(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u76 Z499 76),(R Z4533 u32 32),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1384,Z6006,Z1384,Z1384⟩,⟨(R Z2236 u111 111),(R Z7345 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),Z6394,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z7688,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z809 76) 80),(R Z4853 u32 32),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1565 29),Z6414,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7694,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z129 65),Z3822,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,(R Z5259 u32 32),Z997,Z997⟩,⟨Z1826,Z6724,Z1826,Z1826⟩,(R u113 Z2616 113)⟩,⟨⟨Z296,Z4255,Z296,Z296⟩,⟨Z1174,(R Z5536 u32 32),Z1174,Z1174⟩,⟨Z2041,(R Z7001 u104 104),Z2041,Z2041⟩,Z2979⟩,⟨⟨Z504,(R Z4547 u32 32),Z504,Z504⟩,⟨Z1396,(R Z6026 u64 64),Z1396,Z1396⟩,⟨Z2242,Z7363,Z2242,Z2242⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5062 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6531 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z7724,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3876,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1024,(R Z5352 u32 32),Z1024,Z1024⟩,⟨Z1848,Z6803,Z1848,Z1848⟩,(R u113 Z2714 113)⟩,⟨⟨(R u103 Z342 103),Z4319,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R u24 Z1227 24) u32 32) u56 56),Z5610,(R (R (R u24 Z1227 24) u32 32) u56 56),(R (R (R u24 Z1227 24) u32 32) u56 56)⟩,⟨Z2150,Z7121,Z2150,Z2150⟩,(R u127 Z3042 127)⟩,⟨⟨(R u76 Z545 76),Z4753,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1441,(R Z6098 u64 64),Z1441,Z1441⟩,⟨(R u76 Z2277 76),(R Z7514 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z5102,Z931,Z931⟩,⟨Z1752,Z6578,Z1752,Z1752⟩,⟨(R u49 Z2526 49),(R Z7753 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4006 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5421,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6855 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u24 Z372 24),Z4384,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1328,(R Z5718 u32 32),Z1328,Z1328⟩,⟨Z2176,(R Z7219 u104 104),Z2176,Z2176⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4788 u32 32),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1483 29),Z6194,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z7554,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z5163,Z970,Z970⟩,⟨(R u103 Z1797 103),(R Z6658 u119 119),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),(R Z7800 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4150,Z276,Z276⟩,⟨Z1140,Z5476,Z1140,Z1140⟩,⟨Z1957,Z6894,Z1957,Z1957⟩,(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120)⟩,⟨⟨Z478,Z4507,Z478,Z478⟩,⟨Z1357,Z5958,Z1357,Z1357⟩,⟨Z2199,Z7275,Z2199,Z2199⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩,⟨⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z6362,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),(R Z7609 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4861,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6426,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u80 Z2477 80),Z7699,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z147,Z3830,Z147,Z147⟩,⟨(R u24 Z1001 24),(R Z5266 u32 32),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,Z6738,Z1830,Z1830⟩,(R u60 Z2648 60)⟩,⟨⟨Z300,(R Z4269 u32 32),Z300,Z300⟩,⟨(R (R Z1196 u88 88) u119 119),Z5552,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7013 u104 104),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z2991⟩,⟨⟨Z524,Z4583,Z524,Z524⟩,⟨Z1407,Z6046,Z1407,Z1407⟩,⟨Z2247,Z7378,Z2247,Z2247⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,Z5073,Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6542,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7731 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3881,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1031,(R Z5363 u32 32),Z1031,Z1031⟩,⟨Z1858,Z6815,Z1858,Z1858⟩,Z2754⟩,⟨⟨(R u103 Z346 103),Z4331,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5645,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z7139,Z2156,Z2156⟩,(R u60 Z3054 60)⟩,⟨⟨Z564,Z4759,Z564,Z564⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R u76 Z2286 76),(R Z7531 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R Z5127 u32 32),Z936,Z936⟩,⟨Z1758,(R Z6602 u104 104),Z1758,Z1758⟩,⟨(R u49 Z2530 49),(R Z7769 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z4011,Z244,Z244⟩,⟨(R u93 Z1088 93),Z5436,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6860 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2780⟩,⟨⟨(R u80 Z390 80),Z4415,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1337,(R Z5732 u32 32),Z1337,Z1337⟩,⟨Z2180,Z7239,Z2180,Z2180⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4793,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1487 93),(R Z6218 u119 119),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z7579,Z2329,Z2329⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z984,Z5194,Z984,Z984⟩,⟨(R u103 Z1808 103),Z6678,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),(R Z7810 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z4167,Z283,Z283⟩,⟨(R Z1144 u88 88),(R Z5510 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),Z6946,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z488 76),(R Z4518 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1368,Z5978,Z1368,Z1368⟩,⟨Z2212,(R Z7312 u104 104),Z2212,Z2212⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩,⟨⟨(R u80 Z712 80),Z4829,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1528 93),(R Z6371 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z7614 u119 119),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z827 80),Z4871,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1593 93),(R Z6446 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z7707 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3861,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1005,(R Z5316 u32 32),Z1005,Z1005⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z323 u39 39),Z4275,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1200 u119 119),Z5589,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u109 Z2110 109),Z7059,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z533 u12 12),Z4615,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,⟨(R u60 Z2256 60),(R Z7396 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5081,Z920,Z920⟩,⟨Z1725,(R Z6554 u119 119),Z1725,Z1725⟩,⟨(R u113 Z2517 113),(R Z7742 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3986,Z186,Z186⟩,⟨(R Z1038 u88 88),(R Z5368 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u104 104),Z6836,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u120 Z2764 120)⟩,⟨⟨(R u24 Z356 24),Z4336,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R Z5657 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,(R (R Z7151 u64 64) u104 104),Z2161,Z2161⟩,(R u60 Z3062 60)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4769,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1461 u124 124),(R Z6138 u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2302 45),(R Z7541 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z957,(R Z5139 u32 32),Z957,Z957⟩,⟨Z1762,(R Z6622 u104 104),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z7776,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z4042,Z256,Z256⟩,⟨(R u24 Z1108 24),(R Z5455 u32 32),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1934,Z6866,Z1934,Z1934⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u1 Z414 1),Z4430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,(R Z5741 u32 32),Z1348,Z1348⟩,⟨Z2184,Z7245,Z2184,Z2184⟩,Z3196⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4803,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z6242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z7585,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5213,Z989,Z989⟩,⟨Z1818,(R (R Z6698 u64 64) u119 119),Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z7820,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z288,Z4190,Z288,Z288⟩,⟨Z1148,Z5519,Z1148,Z1148⟩,⟨Z1975,Z6982,Z1975,Z1975⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z496 76),(R Z4529 u32 32),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,(R Z5998 u104 104),Z1381,Z1381⟩,⟨Z2229,Z7326,Z2229,Z2229⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R Z745 u16 16),(R Z4838 u32 32),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),Z6382,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z7620,Z2381,Z2381⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4896,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1648 80),Z6510,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2497 49),Z7713,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3868,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1017,Z5330,Z1017,Z1017⟩,⟨Z1838,Z6793,Z1838,Z1838⟩,Z2681⟩,⟨⟨(R u103 Z335 103),Z4306,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1213 24),(R Z5601 u32 32),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2122 109),(R Z7099 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u76 Z541 76),Z4702,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1417 60),Z6082,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2270,Z7495,Z2270,Z2270⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5093,Z926,Z926⟩,⟨Z1737,(R Z6566 u64 64),Z1737,Z1737⟩,⟨Z2522,Z7748,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z5388,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),(R Z6847 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 Z2771 120)⟩,⟨⟨(R u24 Z363 24),Z4363,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1321,(R Z5710 u32 32),Z1321,Z1321⟩,⟨Z2171,(R Z7167 u119 119),Z2171,Z2171⟩,(R u60 Z3072 60)⟩,⟨⟨(R u76 Z600 76),Z4777,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1472 29),(R Z6154 u119 119),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R (R Z7545 u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3425⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨Z962,(R Z5146 u32 32),Z962,Z962⟩,⟨(R Z1788 u39 39),(R Z6638 u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z7789,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z264,Z4130,Z264,Z264⟩,⟨Z1127,(R Z5462 u32 32),Z1127,Z1127⟩,⟨Z1943,Z6876,Z1943,Z1943⟩,(R u120 (R (R Z2887 u104 104) u119 119) 120)⟩,⟨⟨Z459,(R Z4470 u32 32),Z459,Z459⟩,⟨Z1353,Z5800,Z1353,Z1353⟩,⟨Z2188,(R Z7265 u104 104),Z2188,Z2188⟩,(R Z3207 u125 125)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4808,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z6274,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z7605 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R Z5224 u32 32),Z993,Z993⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7835,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z4219,Z292,Z292⟩,⟨(R u24 Z1158 24),Z5527,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6989,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u76 Z500 76),(R Z4534 u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1385,Z6010,Z1385,Z1385⟩,⟨(R Z2237 u111 111),Z7346,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3317⟩,⟨⟨(R u80 Z755 80),Z4847,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),(R Z6398 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,(R Z7689 u104 104),Z2435,Z2435⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z810 76) 80),(R Z4854 u32 32),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),(R Z6418 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7695,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R Z5261 u32 32),Z998,Z998⟩,⟨Z1827,Z6725,Z1827,Z1827⟩,(R u113 Z2617 113)⟩,⟨⟨Z297,Z4256,Z297,Z297⟩,⟨Z1186,(R Z5537 u32 32),Z1186,Z1186⟩,⟨Z2043,(R Z7009 u104 104),Z2043,Z2043⟩,Z2982⟩,⟨⟨Z505,Z4555,Z505,Z505⟩,⟨Z1401,(R Z6027 u64 64),Z1401,Z1401⟩,⟨Z2243,Z7364,Z2243,Z2243⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5066,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6534,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z7725,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z1025,Z5353,Z1025,Z1025⟩,⟨Z1852,(R Z6810 u104 104),Z1852,Z1852⟩,(R u113 Z2726 113)⟩,⟨⟨Z343,(R Z4326 u32 32),Z343,Z343⟩,⟨(R u29 Z1255 29),Z5611,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z7129 u104 104),Z2151,Z2151⟩,(R u127 Z3043 127)⟩,⟨⟨(R u76 Z547 76),Z4756,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1442 76),Z6102,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2279,Z7516,Z2279,Z2279⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z5104 u32 32),Z932,Z932⟩,⟨Z1753,Z6582,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z7756,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4007 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5422,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z6856 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z380,Z4387,Z380,Z380⟩,⟨Z1329,(R Z5719 u32 32),Z1329,Z1329⟩,⟨Z2177,Z7220,Z2177,Z2177⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z605 76),Z4789,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1484 93),(R Z6202 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z7559,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z971,Z5172,Z971,Z971⟩,⟨(R u103 Z1798 103),Z6662,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,(R (R Z7802 u64 64) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z277,Z4151,Z277,Z277⟩,⟨Z1141,Z5479,Z1141,Z1141⟩,⟨Z1967,Z6895,Z1967,Z1967⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨(R Z480 u12 12),(R Z4514 u32 32),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨Z2209,Z7280,Z2209,Z2209⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z696,Z4826,Z696,Z696⟩,⟨(R u29 Z1509 29),Z6366,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),(R (R Z7611 u64 64) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4863,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1590 93),Z6430,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2480 80),Z7702,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z148,Z3854,Z148,Z148⟩,⟨(R u24 Z1002 24),Z5292,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,Z6739,Z1831,Z1831⟩,(R Z2651 u56 56)⟩,⟨⟨Z308,(R Z4270 u32 32),Z308,Z308⟩,⟨(R (R Z1197 u88 88) u119 119),Z5567,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7015 u64 64) u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z2992⟩,⟨⟨Z528,Z4595,Z528,Z528⟩,⟨Z1408,Z6050,Z1408,Z1408⟩,⟨(R u60 Z2248 60),Z7380,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z5077 u32 32),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6543,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z7738,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,(R Z3931 u32 32),Z183,Z183⟩,⟨Z1035,(R Z5364 u32 32),Z1035,Z1035⟩,⟨Z1859,(R Z6831 u104 104),Z1859,Z1859⟩,(R Z2757 u56 56)⟩,⟨⟨Z347,Z4332,Z347,Z347⟩,⟨(R u93 Z1287 93),(R Z5653 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z7145 u104 104),Z2157,Z2157⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4761,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1451 76),Z6126,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2289 u124 124),Z7533,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z5131,Z941,Z941⟩,⟨Z1759,(R Z6606 u104 104),Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R Z7770 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z4015,Z247,Z247⟩,⟨Z1091,Z5438,Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z6861 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2785⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4422,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,(R Z5733 u32 32),Z1342,Z1342⟩,⟨Z2181,(R Z7240 u104 104),Z2181,Z2181⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4794,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1489 93),Z6226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z7580 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,(R Z5197 u32 32),Z985,Z985⟩,⟨(R u103 Z1809 103),Z6682,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),(R (R Z7812 u104 104) u119 119),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z4170,Z285,Z285⟩,⟨(R Z1145 u88 88),Z5511,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6951 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z489 76),(R Z4519 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨Z2217,Z7313,Z2217,Z2217⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z714,Z4831,Z714,Z714⟩,⟨(R u93 Z1529 93),Z6374,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z7615,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z4874,Z830,Z830⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6494,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2493 49),(R Z7709 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z164,Z3863,Z164,Z164⟩,⟨(R u24 Z1006 24),Z5317,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1835,(R Z6747 u64 64),Z1835,Z1835⟩,(R u120 Z2667 120)⟩,⟨⟨Z329,Z4276,Z329,Z329⟩,⟨(R u24 Z1202 24),Z5593,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),Z7061,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z534 u12 12),Z4651,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1412,(R Z6070 u104 104),Z1412,Z1412⟩,⟨(R u60 Z2259 60),Z7490,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5090,Z922,Z922⟩,⟨Z1734,Z6558,Z1734,Z1734⟩,⟨(R u113 Z2518 113),(R Z7743 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3990,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1039,(R Z5371 u32 32),Z1039,Z1039⟩,⟨(R Z1866 u104 104),(R Z6840 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2768⟩,⟨⟨Z357,Z4347,Z357,Z357⟩,⟨Z1304,(R Z5658 u32 32),Z1304,Z1304⟩,⟨Z2164,Z7152,Z2164,Z2164⟩,(R u60 Z3066 60)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4773 u32 32),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1468 29),Z6142,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z7542 u104 104) u119 119),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5141 u32 32),Z958,Z958⟩,⟨Z1763,(R (R Z6626 u64 64) u104 104),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z7779,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4043,Z261,Z261⟩,⟨(R u24 Z1111 24),(R Z5457 u32 32),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,(R Z6868 u64 64),Z1936,Z1936⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨(R u65 Z434 65),Z4450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5745 u32 32),Z1349,Z1349⟩,⟨Z2185,(R Z7249 u104 104),Z2185,Z2185⟩,Z3197⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4804,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z6254,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),(R Z7587 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),Z5215,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1819,(R Z6711 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z7824,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z4194,Z289,Z289⟩,⟨(R u24 Z1151 24),(R Z5521 u32 32),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1976 u104 104),(R Z6984 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2946⟩,⟨⟨(R u76 Z497 76),(R Z4530 u32 32),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z6002,Z1382,Z1382⟩,⟨Z2230,Z7343,Z2230,Z2230⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R Z746 u16 16),Z4839,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),(R Z6386 u119 119),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z7625,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5057,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z6514,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R Z7714 u119 119),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3873,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1018,Z5331,Z1018,Z1018⟩,⟨Z1839,Z6795,Z1839,Z1839⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z336 103),Z4314,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5602 u32 32),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2128 109),Z7104,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u76 Z542 76),Z4703,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u60 Z1422 60),(R Z6086 u119 119),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u76 Z2272 76),Z7498,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z5095,Z927,Z927⟩,⟨Z1749,(R Z6567 u64 64),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z7749,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3997,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1056 29),Z5398,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1870 u104 104),(R Z6848 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u24 Z365 24),(R Z4377 u32 32),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1322,(R Z5711 u32 32),Z1322,Z1322⟩,⟨Z2172,(R Z7180 u104 104),Z2172,Z2172⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u76 Z601 76),Z4779,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1473 29),Z6178,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z7546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z967,Z5152,Z967,Z967⟩,⟨Z1789,(R Z6650 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z7795 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z4136,Z267,Z267⟩,⟨Z1128,Z5464,Z1128,Z1128⟩,⟨Z1946,(R Z6882 u64 64),Z1946,Z1946⟩,(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩,⟨⟨Z465,(R Z4471 u32 32),Z465,Z465⟩,⟨Z1354,Z5809,Z1354,Z1354⟩,⟨Z2189,(R Z7267 u104 104),Z2189,Z2189⟩,(R Z3208 u125 125)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4811,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z6278 u119 119),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R Z7606 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z994 24),(R Z5236 u32 32),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1823,Z6721,Z1823,Z1823⟩,⟨(R u113 Z2604 113),(R Z7841 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z4231,Z293,Z293⟩,⟨Z1160,(R Z5532 u32 32),Z1160,Z1160⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z6993 u104 104),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z501 76),(R Z4535 u32 32),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1388,(R Z6014 u119 119),Z1388,Z1388⟩,⟨(R Z2238 u111 111),Z7347,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3318⟩,⟨⟨(R Z776 u111 111),(R Z4849 u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1552,(R Z6399 u64 64),Z1552,Z1552⟩,⟨(R Z2456 u64 64),Z7690,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32039 ok32039)
