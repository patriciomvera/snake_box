import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s21137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144037462332391470) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 140754334695542) (lf 64325255864341) (lf 64325255864341)) (lf 15638241445) (lf 3342703)) (node (node (lf 95117487743109) (lf 138002668584968) (lf 95117487743109) (lf 95117487743109)) (node (lf 8523358271) (lf 9076734923155465437220) (lf 8523358271) (lf 8523358271)) (lf 16040943791) (lf 1144008874291871788)) (node (node (lf 1843345) (lf 91269867290646) (lf 1843345) (lf 1843345)) (lf 14027399365) (lf 66528440393785) (lf 954857688666570768)) (node (node (lf 11342758052) (lf 891820488761327684) (lf 11342758052) (lf 11342758052)) (lf 1843415) (lf 3162383) (lf 9150359772062875484200))) (node (node (node (lf 7158066364012550996100) (lf 9371909859828724056118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465887019174) (lf 129749620293640) (lf 104465887019174) (lf 104465887019174)) (lf 6912794663) (lf 3539327)) (node (node (lf 9961448974183116652550) (lf 738675560435449868) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 17248559295) (lf 1153030369411907652) (lf 17248559295) (lf 17248559295)) (lf 7986913395) (lf 138550143377454)) (node (node (lf 125905692598437) (lf 90170355810340) (lf 125905692598437) (lf 125905692598437)) (lf 936861435992506508) (lf 2072827) (lf 7379562399781945344016)) (node (node (lf 7315234829) (lf 936857584546742342) (lf 7315234829) (lf 7315234829)) (lf 1728667) (lf 3195173) (lf 954868685393625128))) (node (node (node (lf 1105927) (lf 138553499058240) (lf 1105927) (lf 1105927)) (node (lf 11511308769138242404392) (lf 6125057699778824273932) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 136904835899561) (lf 123158389719056)) (node (node (lf 44531361882121) (lf 140754333827084) (lf 44531361882121) (lf 44531361882121)) (node (lf 8412670172896167502018) (lf 1153051260938453072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905641074869) (lf 138551351337024)) (node (node (lf 96218610196615) (lf 91269867438118) (lf 96218610196615) (lf 96218610196615)) (lf 1071978771065127054) (lf 9445881521099733975230) (lf 1144026465202847760)) (node (node (lf 1071961176664260774) (lf 1130533262801600592) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 843843) (lf 3178809) (lf 1008905284120641580))) (node (node (node (lf 9740061023700435124228) (lf 85221546491912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2056347) (lf 140753058463766) (lf 2056347) (lf 2056347)) (lf 130307900154029) (lf 900827139132686376)) (node (node (lf 47832447049751) (lf 1098963530759962638) (lf 47832447049751) (lf 47832447049751)) (lf 44535120453701) (lf 140204444672231) (lf 139654889758846)) (node (node (lf 2751782921) (lf 140748629696550) (lf 2751782921) (lf 2751782921)) (lf 8929188018558074372242) (lf 3219847) (lf 1008901984646184990)) (node (node (lf 532521) (lf 140754334580840) (lf 532521) (lf 532521)) (lf 1990819) (lf 3293509) (lf 1144037462198173740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911881727377460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574692) (lf 108856348950536) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443547845) (lf 3309943)) (node (node (lf 774698310208405636) (lf 138004547862536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8523341871) (lf 9076861025044543668262) (lf 8523341871) (lf 8523341871)) (lf 17114718383) (lf 864786796906020910)) (node (node (lf 319523) (lf 138001863180310) (lf 319523) (lf 319523)) (lf 1044949476249747652) (lf 1693419988264484920) (lf 7379481334988652527632)) (node (node (lf 15570641062) (lf 1044942876092203076) (lf 15570641062) (lf 15570641062)) (lf 1843413) (lf 3277077) (lf 7379481348182792060968))) (node (node (node (lf 2483101701) (lf 954873085050814528) (lf 2483101701) (lf 2483101701)) (node (lf 135252682399910) (lf 1107993268392067080) (lf 135252682399910) (lf 135252682399910)) (lf 15638257831) (lf 783715955024183312)) (node (node (lf 11745239183) (lf 882790748511567884) (lf 11745239183) (lf 11745239183)) (node (lf 1614019) (lf 9076843027138708570180) (lf 1614019) (lf 1614019)) (lf 16577880275) (lf 123158390014004)) (node (node (lf 99517413499013) (lf 1130512369127571492) (lf 99517413499013) (lf 99517413499013)) (lf 14027382927) (lf 141304224719085) (lf 1135012668877832208)) (node (node (lf 1062952877763674276) (lf 1062958374113345606) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1843423) (lf 3326245) (lf 9371846801737359360040))) (node (node (node (lf 4764803079) (lf 123159665279062) (lf 4764803079) (lf 4764803079)) (node (lf 1548467) (lf 7674584203072756809742) (lf 1548467) (lf 1548467)) (lf 1117020816129425576) (lf 756694358199435294)) (node (node (lf 114908697059469) (lf 747682759824424974) (lf 114908697059469) (lf 114908697059469)) (node (lf 8412670172895966150788) (lf 9076897092324469669996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298276040563618513108) (lf 1144024269602144328)) (node (node (lf 127004935774343) (lf 891803996086911014) (lf 127004935774343) (lf 127004935774343)) (lf 14027432137) (lf 141304359002305) (lf 1135024763505917968)) (node (node (lf 8781505959233624260750) (lf 1130537660848177232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1925349) (lf 3359035) (lf 1008911881190506540))) (node (node (node (lf 9740205152083120300038) (lf 10402054152) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 532541) (lf 8560036937906308562980) (lf 532541) (lf 532541)) (lf 139104127393965) (lf 783720904101576748)) (node (node (lf 1269907) (lf 16844783636) (lf 1269907) (lf 1269907)) (lf 44535120453641) (lf 140204310421719) (lf 1008893187613507600)) (node (node (lf 57727112241161) (lf 108862053597240) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 3318163) (lf 7896071241543333707806)) (node (node (lf 3691421747) (lf 1130537662727225452) (lf 3691421747) (lf 3691421747)) (lf 7852597349) (lf 3227975) (lf 7896026214343152943150)))) (node (node (node (node (lf 1335429) (lf 1117015864970772532) (lf 1335429) (lf 1335429)) (node (lf 134153036538020) (lf 936838887815544840) (lf 134153036538020) (lf 134153036538020)) (lf 7986815079) (lf 3187075)) (node (node (lf 918828891648401540) (lf 138005084798984) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953575583) (lf 1044942872669356088) (lf 12953575583) (lf 12953575583)) (lf 909421) (lf 900815587818102830)) (node (node (lf 1400995) (lf 138004279394326) (lf 1400995) (lf 1400995)) (lf 1663115) (lf 16712130805) (lf 918833289694183440)) (node (node (lf 90068884478223274941366282) (lf 1071964473856475204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1843401) (lf 3326231) (lf 954862088323760168))) (node (node (node (lf 4630618117) (lf 123158994092096) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558569) (lf 1107994367903711240) (lf 35737953558569) (lf 35737953558569)) (lf 16577781959) (lf 819744752043212816)) (node (node (lf 6420178585566483398790) (lf 1044920335097200652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1613893) (lf 9076734941847163109446) (lf 1613893) (lf 1613893)) (lf 139104933028083) (lf 123158390030390)) (node (node (lf 8412526037914533249156) (lf 1130531060825522212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16040681615) (lf 1139548161054703804) (lf 9150485859658302554128)) (node (node (lf 3154436111) (lf 1098987171132375110) (lf 3154436111) (lf 3154436111)) (lf 2089183) (lf 3260711) (lf 1117015864165466152))) (node (node (node (lf 2617434119) (lf 16913268948) (lf 2617434119) (lf 2617434119)) (node (lf 1564843) (lf 936838887815544852) (lf 1564843) (lf 1564843)) (lf 1117020815994978472) (lf 123156242350110)) (node (node (lf 1543675923) (lf 1130512367651176462) (lf 1543675923) (lf 1543675923)) (lf 98531217821732469624815622) (lf 69827109511255) (lf 139651668533374)) (node (node (lf 8486285992611741450374) (lf 1044926383417786406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101206673) (lf 141304224751841) (lf 1144037460319125520)) (node (node (lf 385069) (lf 1062977065811017832) (lf 385069) (lf 385069)) (lf 1925351) (lf 3375425) (lf 1135017068803457068))) (node (node (node (lf 9597722763) (lf 137999849668616) (lf 9597722763) (lf 9597722763)) (node (lf 12953559213) (lf 1062939679261130788) (lf 12953559213) (lf 12953559213)) (lf 1135037413930401964) (lf 864785697394393132)) (node (node (lf 157234323775510) (lf 114359611818004) (lf 157234323775510) (lf 157234323775510)) (lf 57729259970569) (lf 9372063017957968363734) (lf 918826692624318480)) (node (node (lf 31338833158153) (lf 127553751547960) (lf 31338833158153) (lf 31338833158153)) (lf 16577650887) (lf 3178761) (lf 138553498779678)) (node (node (lf 12282388627) (lf 140754334613612) (lf 12282388627) (lf 12282388627)) (lf 7315693637) (lf 3318163) (lf 954868685796278318)))) (node (node (node (node (lf 1597575) (lf 1008911881861595190) (lf 1597575) (lf 1597575)) (node (lf 65424767508503) (lf 107756703383560) (lf 65424767508503) (lf 65424767508503)) (lf 7449927751) (lf 3383707)) (node (node (lf 25840603766799) (lf 17181925384) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 1108015258624950328) (lf 12819226783) (lf 12819226783)) (lf 893033) (lf 123156980588590)) (node (node (lf 88255274378863047984037892) (lf 138005219033110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912724033677) (lf 141303956283625) (lf 918834389205827600)) (node (node (lf 1417261) (lf 1107993270875504708) (lf 1417261) (lf 1417261)) (lf 1827019) (lf 3408159) (lf 7896026211044618059816))) (node (node (node (lf 11074117765) (lf 1008923977160769600) (lf 11074117765) (lf 11074117765)) (node (lf 66524279119913) (lf 140751447654408) (lf 66524279119913) (lf 66524279119913)) (lf 8121032777) (lf 900827137522073616)) (node (node (lf 44531361898509) (lf 1071941932861472780) (lf 44531361898509) (lf 44531361898509)) (node (lf 117111747322053) (lf 9076861042636729712710) (lf 117111747322053) (lf 117111747322053)) (lf 139104933028069) (lf 900827140743299136)) (node (node (lf 88859811084653856798556166) (lf 1098968479434702884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1071978771065159878) (lf 141304358953199) (lf 963882480107700240)) (node (node (lf 131404458746023) (lf 140754334302278) (lf 131404458746023) (lf 131404458746023)) (lf 1843409) (lf 3244337) (lf 7084333445201925619756))) (node (node (node (lf 13355835527) (lf 1144037465016746070) (lf 13355835527) (lf 13355835527)) (node (lf 1466523) (lf 936856480001851414) (lf 1466523) (lf 1466523)) (lf 9224444023324234301610) (lf 783718705078321192)) (node (node (lf 1243022085866012676) (lf 1062934733740933134) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 14430036103) (lf 113038991888536552793096246) (lf 16913268899)) (node (node (lf 2751782949) (lf 1071947981182058534) (lf 2751782949) (lf 2751782949)) (lf 14430150867) (lf 1157564758855778496) (lf 7379472335485979164702)) (node (node (lf 385041) (lf 1099005862830047336) (lf 385041) (lf 385041)) (lf 1990891) (lf 3178821) (lf 138552156717100))) (node (node (node (lf 9887652990688889487364) (lf 138001863180296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16980091053) (lf 8560226089090658467876) (lf 16980091053) (lf 16980091053)) (lf 8523735087) (lf 116559776604204)) (node (node (lf 1302673) (lf 130852286480404) (lf 1302673) (lf 1302673)) (lf 128106595147973) (lf 9372063017957162926262) (lf 6715389541134645952528)) (node (node (lf 7046897705) (lf 138004682096696) (lf 7046897705) (lf 7046897705)) (lf 14430150857) (lf 3293449) (lf 7084324435803647606824)) (node (node (lf 1482805) (lf 140753461534830) (lf 1482805) (lf 1482805)) (lf 6778560549) (lf 3178857) (lf 123159530815534))))) (node (node (node (node (node (lf 90117) (lf 7379517383576880857140) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 140746883694600) (lf 64324987297813) (lf 64324987297813)) (lf 16443613413) (lf 3309941)) (node (node (lf 112709673787525) (lf 127553751547912) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228309023) (lf 1153035864822644772) (lf 4228309023) (lf 4228309023)) (lf 17114718439) (lf 810743601377476654)) (node (node (lf 1843393) (lf 137999849668630) (lf 1843393) (lf 1843393)) (lf 128107132035269) (lf 66528440295481) (lf 7895981161854204739600)) (node (node (lf 127554691580068) (lf 1130512371275055172) (lf 127554691580068) (lf 127554691580068)) (lf 1761481) (lf 3211535) (lf 1135001675372003368))) (node (node (node (lf 1089541) (lf 1117015865104990262) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161190) (lf 891820483057057800) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040927463) (lf 711647908310794256)) (node (node (lf 96216999387275) (lf 1130493675819008012) (lf 96216999387275) (lf 96216999387275)) (node (lf 140750441922748) (lf 8560226106682844512324) (lf 140750441922748) (lf 140750441922748)) (lf 16577896691) (lf 138551552753710)) (node (node (lf 99517145063557) (lf 137999715598372) (lf 99517145063557) (lf 99517145063557)) (lf 1062963875027697804) (lf 2089211) (lf 918839886764048400)) (node (node (lf 59926403915789) (lf 1130517868967493702) (lf 59926403915789) (lf 59926403915789)) (lf 2056395) (lf 3227941) (lf 1008911880922071080))) (node (node (node (lf 1006706695) (lf 1144037463540351040) (lf 1006706695) (lf 1006706695)) (node (lf 499763) (lf 7674584201973245181964) (lf 499763) (lf 499763)) (lf 128108474212521) (lf 1116982327450206224)) (node (node (lf 5435957261) (lf 85221680775182) (lf 5435957261) (lf 5435957261)) (node (lf 7822338331541218279556) (lf 9076861061328427384936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104664461525) (lf 112163609403464)) (node (node (lf 127005338443943) (lf 137999849816102) (lf 127005338443943) (lf 127005338443943)) (lf 1071978770662473870) (lf 9445881521099197104318) (lf 123159530569744)) (node (node (lf 1071952929991475342) (lf 1071971070926241872) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 843811) (lf 3211577) (lf 1008906383632285740))) (node (node (node (lf 9740205138888510980100) (lf 85221680726024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9224227824150015983770) (lf 1108015258624950294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 139104127590605) (lf 123156577935400)) (node (node (lf 10256632915856606773254) (lf 140754333843470) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729259987013) (lf 140204444672183) (lf 7379409277394614468624)) (node (node (lf 7046766631) (lf 140754334040102) (lf 7046766631) (lf 7046766631)) (lf 134704470319301) (lf 3227907) (lf 1008905283181117470)) (node (node (lf 335889) (lf 1071986464089030764) (lf 335889) (lf 335889)) (lf 8929278100447367282850) (lf 3342661) (lf 954862088726413358)))) (node (node (node (node (lf 1106053) (lf 123158993993780) (lf 1106053) (lf 1106053)) (node (lf 134153036538034) (lf 114354578178056) (lf 134153036538034) (lf 134153036538034)) (lf 16443547813) (lf 3342711)) (node (node (lf 918813498284261508) (lf 130852286480392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341855) (lf 1153052357631524902) (lf 8523341855) (lf 8523341855)) (lf 1144045712696983726) (lf 878307492130979886)) (node (node (lf 352291) (lf 108862053597206) (lf 352291) (lf 352291)) (lf 1679563) (lf 1693419988130267192) (lf 918829991159250960)) (node (node (lf 15570641060) (lf 1130531062973005892) (lf 15570641060) (lf 15570641060)) (lf 1745097) (lf 3326229) (lf 918829992769863720))) (node (node (node (lf 4630585349) (lf 1008916280579260480) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220161190) (lf 140750642249736) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577847527) (lf 878297594512916496)) (node (node (lf 11745222795) (lf 891797947766325260) (lf 11745222795) (lf 11745222795)) (node (lf 1630403) (lf 1153049061109858372) (lf 1630403) (lf 1630403)) (lf 9224480056519836713138) (lf 138550546030644)) (node (node (lf 125906229502117) (lf 936838892849070116) (lf 125906229502117) (lf 125906229502117)) (lf 16040730767) (lf 1153060609606975724) (lf 954873081829589008)) (node (node (lf 1062952877763674252) (lf 1130533262130511942) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 17114603743) (lf 3162407) (lf 116561924128808))) (node (node (node (lf 1543626759) (lf 136354475901048) (lf 1543626759) (lf 1543626759)) (node (lf 1548443) (lf 1153012773601722382) (lf 1548443) (lf 1548443)) (lf 1049465172316979368) (lf 774708756708950046)) (node (node (lf 14026940559) (lf 85221681070094) (lf 14026940559) (lf 14026940559)) (node (lf 1630279) (lf 1153056760375722092) (lf 1630279) (lf 1630279)) (lf 9298276040563618513076) (lf 15034056867)) (node (node (lf 100617059360903) (lf 1130512369261789222) (lf 100617059360903) (lf 100617059360903)) (lf 15101206733) (lf 141304358969569) (lf 9371909838938003128336)) (node (node (lf 3154485289) (lf 1107999867945271376) (lf 3154485289) (lf 3154485289)) (lf 1990885) (lf 3391803) (lf 918844286689673260))) (node (node (node (lf 9740205152083120300036) (lf 16844505096) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094074925) (lf 8707610890496253411364) (lf 4094074925) (lf 4094074925)) (lf 1135037413930598604) (lf 878297596391964716)) (node (node (lf 1269899) (lf 107762541953044) (lf 1269899) (lf 1269899)) (lf 57729259986953) (lf 140204310421687) (lf 6346436645261274316816)) (node (node (lf 3825541157) (lf 138001997414456) (lf 3825541157) (lf 3825541157)) (lf 65426780905495) (lf 3350935) (lf 1008911880250982430)) (node (node (lf 12282405043) (lf 1108015261108060268) (lf 12282405043) (lf 12282405043)) (lf 7047258181) (lf 3260743) (lf 1008906383766503470)))) (node (node (node (node (lf 1597573) (lf 138553498959924) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 1062939679260966920) (lf 1499191) (lf 1499191)) (lf 7047274567) (lf 3219847)) (node (node (lf 1171471) (lf 135250333057032) (lf 1171471) (lf 1171471)) (node (lf 17114341567) (lf 1044949469739221048) (lf 17114341567) (lf 17114341567)) (lf 7449944145) (lf 112163273687086)) (node (node (lf 1466531) (lf 129752774836246) (lf 1466531) (lf 1466531)) (lf 130305886871749) (lf 141303956300009) (lf 7896017190651223769104)) (node (node (lf 11745468587) (lf 1130534361507938372) (lf 11745468587) (lf 11745468587)) (lf 2040033) (lf 3375389) (lf 1008905283852206120))) (node (node (node (lf 2483200005) (lf 963886881375436864) (lf 2483200005) (lf 2483200005)) (node (lf 66524816023607) (lf 140750776483848) (lf 66524816023607) (lf 66524816023607)) (lf 16577781927) (lf 864780748316999696)) (node (node (lf 1187857) (lf 1130531059214909452) (lf 1187857) (lf 1187857)) (node (lf 1459205866317692932) (lf 1153035867104346182) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 136905641320629) (lf 1116999922186387510)) (node (node (lf 8412526040113556504708) (lf 1062939682415673380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14966907023) (lf 2089087) (lf 1135017066924408848)) (node (node (lf 7449468967) (lf 1107994370387132486) (lf 7449468967) (lf 7449468967)) (lf 1826975) (lf 3309863) (lf 138553498861608))) (node (node (node (lf 4764917767) (lf 139653010849918) (lf 4764917767) (lf 4764917767)) (node (lf 1564827) (lf 1108015258624950292) (lf 1564827) (lf 1564827)) (lf 7449976939) (lf 123158389833758)) (node (node (lf 115460667555987) (lf 936833944174329870) (lf 115460667555987) (lf 115460667555987)) (lf 12027736550504384708614) (lf 69827109511223) (lf 15034122435)) (node (node (lf 8486322021408760414342) (lf 1130531060959739942) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 114912724066449) (lf 141304224751809) (lf 6346436652957855711262)) (node (node (lf 3154452497) (lf 1130533264412213352) (lf 3154452497) (lf 3154452497)) (lf 1990887) (lf 3440961) (lf 116561924161580))) (node (node (node (lf 7453250302387237781643) (lf 10402332680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980123837) (lf 1107975676205924388) (lf 16980123837) (lf 16980123837)) (lf 1135037413527748780) (lf 900827139401121836)) (node (node (lf 157234323775502) (lf 127553751547924) (lf 157234323775502) (lf 157234323775502)) (lf 57729796874249) (lf 9372063017957968363702) (lf 7895963147455695224848)) (node (node (lf 57728185999397) (lf 138004279394360) (lf 57728185999397) (lf 57728185999397)) (lf 135804116164807) (lf 3211529) (lf 1144037461258649630)) (node (node (lf 16308953267) (lf 1099009161364930670) (lf 16308953267) (lf 16308953267)) (lf 7315693605) (lf 3514795) (lf 7896071250339426730030)))) (node (node (node (node (lf 1335435) (lf 7896107283534492270646) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 108856349229064) (lf 65424633159703) (lf 65424633159703)) (lf 7449927719) (lf 3408255)) (node (node (lf 25840603750411) (lf 698136016963354636) (lf 25840603750411) (lf 25840603750411)) (node (lf 17114325167) (lf 7674737355146901635140) (lf 17114325167) (lf 17114325167)) (lf 893009) (lf 123156979802158)) (node (node (lf 88255274414891845003001860) (lf 17181925398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306155323533) (lf 17249018101) (lf 7896026197850478526480)) (node (node (lf 3020251173) (lf 1130538759554515012) (lf 3020251173) (lf 3020251173)) (lf 2056415) (lf 3440927) (lf 9150404808059149271080))) (node (node (node (lf 13221601413) (lf 1135024766727143488) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023593) (lf 1108013059601661960) (lf 66524816023593) (lf 66524816023593)) (lf 8121032745) (lf 112159849996304)) (node (node (lf 1140973577) (lf 1130534357749841932) (lf 1140973577) (lf 1140973577)) (node (lf 112713432342661) (lf 9076843033735778336848) (lf 112713432342661) (lf 112713432342661)) (lf 139104933028053) (lf 112163072270400)) (node (node (lf 88859811120682653817520134) (lf 1130537657895387172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 999913480043151502) (lf 141304358887647) (lf 123158993698832)) (node (node (lf 131403384938639) (lf 1044949473161969744) (lf 131403384938639) (lf 131403384938639)) (lf 2105569) (lf 3375413) (lf 1008901985585709100))) (node (node (node (lf 13356032135) (lf 138555109933176) (lf 13356032135) (lf 13356032135)) (node (lf 2056371) (lf 1044942872669356054) (lf 2056371) (lf 2056371)) (lf 1941613) (lf 819747494782369827)) (node (node (lf 30238650327059) (lf 1130533258372415502) (lf 30238650327059) (lf 30238650327059)) (lf 15503777927) (lf 113039213249465437307715638) (lf 16913268931)) (node (node (lf 31338833174565) (lf 1130534359494672422) (lf 31338833174565) (lf 31338833174565)) (lf 16309199059) (lf 1157563659344150720) (lf 1008900885134540830)) (node (node (lf 368681) (lf 1130537662458789992) (lf 368681) (lf 368681)) (lf 1925315) (lf 3195205) (lf 1008923975818592300))) (node (node (node (lf 95117487743115) (lf 108862053597192) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564735) (lf 8707800041680603316260) (lf 1564735) (lf 1564735)) (lf 13503584176538450182190) (lf 123156846370860)) (node (node (lf 1581215) (lf 138005084798996) (lf 1581215) (lf 1581215)) (lf 14027399367) (lf 9372058511608756486326) (lf 7084324422609508073488)) (node (node (lf 7046766601) (lf 138005084799032) (lf 7046766601) (lf 7046766601)) (lf 16711868629) (lf 3326217) (lf 7379472340983537303592)) (node (node (lf 64325255864371) (lf 140754334629998) (lf 64325255864371) (lf 64325255864371)) (lf 15906709733) (lf 3211625) (lf 1008923975952810030))))) (node (node (node (node (node (lf 90119) (lf 1008906384169156660) (lf 90119) (lf 90119)) (node (lf 93091568025198314593337380) (lf 91262015422472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15906676933) (lf 3211639)) (node (node (lf 112711552868493) (lf 138004279394312) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341879) (lf 9076861023945032040484) (lf 8523341879) (lf 8523341879)) (lf 140203773452463) (lf 819750800632234030)) (node (node (lf 123158188507280) (lf 16844783638) (lf 123158188507280) (lf 123158188507280)) (lf 15638012101) (lf 66528306077753) (lf 1008900884195016720)) (node (node (lf 127554691580068) (lf 936856485035114564) (lf 127554691580068) (lf 127554691580068)) (lf 2040023) (lf 3244303) (lf 6641611585233067819048))) (node (node (node (lf 872488965) (lf 138553498976310) (lf 872488965) (lf 872488965)) (node (lf 135252682399922) (lf 936856480001851400) (lf 135252682399922) (lf 135252682399922)) (lf 16577798375) (lf 756694357259911184)) (node (node (lf 96216999387271) (lf 747682759690207244) (lf 96216999387271) (lf 96216999387271)) (node (lf 565315) (lf 9076734940747651481668) (lf 565315) (lf 565315)) (lf 16443662547) (lf 1144009973803499566)) (node (node (lf 125906229469349) (lf 882795697320525860) (lf 125906229469349) (lf 125906229469349)) (lf 1062962225558880396) (lf 2056435) (lf 7896071233846752313360)) (node (node (lf 130303739076749) (lf 1044943975603830854) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 3260709) (lf 918844286421237800))) (node (node (node (lf 1543577607) (lf 1117015866312949832) (lf 1543577607) (lf 1543577607)) (node (lf 1414164371881738282) (lf 1153035863212032012) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 136904835670185) (lf 138549405024272)) (node (node (lf 5435957257) (lf 85221680791566) (lf 5435957257) (lf 5435957257)) (node (lf 8412634141899923931268) (lf 1153056760107286632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104664461493) (lf 963880284506996808)) (node (node (lf 100616656707719) (lf 882796796832153638) (lf 100616656707719) (lf 100616656707719)) (lf 1712209) (lf 141304359002361) (lf 138552693358608)) (node (node (lf 1071961176664260750) (lf 1130534362313244752) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 106994141370981130044981282) (lf 3277113) (lf 918839888643096620))) (node (node (node (lf 79791760605864921497911300) (lf 137998238859272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362575925) (lf 747687701855387684) (lf 4362575925) (lf 4362575925)) (lf 139104127590573) (lf 123158389915688)) (node (node (lf 10256777044238822162438) (lf 90170355646484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 40136939708425) (lf 136905775440055) (lf 918821195066097680)) (node (node (lf 31338833174537) (lf 107762541953080) (lf 31338833174537) (lf 31338833174537)) (lf 16443416773) (lf 3260675) (lf 1008906382692761630)) (node (node (lf 532497) (lf 1130534364192292972) (lf 532497) (lf 532497)) (lf 1876069) (lf 3162439) (lf 1008905284254859310)))) (node (node (node (node (lf 1138821) (lf 1117009267901005876) (lf 1138821) (lf 1138821)) (node (lf 134152566751396) (lf 127550328324104) (lf 134152566751396) (lf 134152566751396)) (lf 15369543845) (lf 3424633)) (node (node (lf 918828891648401546) (lf 138004682096648) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953575607) (lf 891820483057057848) (lf 12953575607) (lf 12953575607)) (lf 7449976937) (lf 900815587817930787)) (node (node (lf 1351843) (lf 114359611818006) (lf 1351843) (lf 1351843)) (lf 15772262603) (lf 141303956300021) (lf 7895990169053459496976)) (node (node (lf 1400875) (lf 1062957274601717828) (lf 1400875) (lf 1400875)) (lf 2040021) (lf 3162391) (lf 1008901985317273640))) (node (node (node (lf 1409392645) (lf 9150485886046581620800) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558581) (lf 936857579513495560) (lf 35737953558581) (lf 35737953558581)) (lf 16040911047) (lf 810737552788455440)) (node (node (lf 11745222791) (lf 1130512367516958732) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 9076861041537218084932) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 900827140072210486)) (node (node (lf 8412526040113757855906) (lf 1130517866685792292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16040681671) (lf 1153060609606975676) (lf 7896107262643771342864)) (node (node (lf 1433647) (lf 1071965573368102982) (lf 1433647) (lf 1433647)) (lf 1827031) (lf 3211559) (lf 123158993895464))) (node (node (node (lf 2617368583) (lf 16913268940) (lf 2617368583) (lf 2617368583)) (node (lf 2056381) (lf 9076861011850404134926) (lf 2056381) (lf 2056381)) (lf 9150634525732254580904) (lf 783715955963707422)) (node (node (lf 14026940557) (lf 882790748645785614) (lf 14026940557) (lf 14026940557)) (lf 12027664485213765386246) (lf 9150688575524852891828) (lf 15034056899)) (node (node (lf 127005875298439) (lf 936839992360697894) (lf 127005875298439) (lf 127005875298439)) (lf 14027432081) (lf 141304358969537) (lf 1117015862554853392)) (node (node (lf 4362461229) (lf 140751448268880) (lf 4362461229) (lf 4362461229)) (lf 1876163) (lf 3522875) (lf 954873083708637228))) (node (node (node (lf 1006739467) (lf 90170355646472) (lf 1006739467) (lf 1006739467)) (node (lf 499765) (lf 936838887815708708) (lf 499765) (lf 499765)) (lf 1135037413930598572) (lf 810742501865848876)) (node (node (lf 156134677839884) (lf 138001863180308) (lf 156134677839884) (lf 156134677839884)) (lf 57729796874309) (lf 140204310323415) (lf 6420223621556246741008)) (node (node (lf 2751766537) (lf 114359611818040) (lf 2751766537) (lf 2751766537)) (lf 14430134471) (lf 3449251) (lf 123158993813534)) (node (node (lf 12148170899) (lf 1130538762238869612) (lf 12148170899) (lf 12148170899)) (lf 7047258149) (lf 3293511) (lf 9150404811357684154414)))) (node (node (node (node (lf 1204359) (lf 1144037462735044660) (lf 1204359) (lf 1204359)) (node (lf 31339772698647) (lf 891803990382395400) (lf 31339772698647) (lf 31339772698647)) (lf 7047274535) (lf 3416479)) (node (node (lf 17043571204107) (lf 138005219033096) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819292335) (lf 1062963868517138488) (lf 12819292335) (lf 12819292335)) (lf 909417) (lf 116559910821934)) (node (node (lf 1351717) (lf 130852286480406) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 17249018103) (lf 1008905282241593360)) (node (node (lf 11745452171) (lf 1098986071620747332) (lf 11745452171) (lf 11745452171)) (lf 2040009) (lf 3391773) (lf 1135006073418580008))) (node (node (node (lf 4630683653) (lf 123159530963008) (lf 4630683653) (lf 4630683653)) (node (lf 35737953542185) (lf 1044949469739221000) (lf 35737953542185) (lf 35737953542185)) (lf 15503777959) (lf 878307490117713936)) (node (node (lf 9346855575561) (lf 1062934733606715404) (lf 9346855575561) (lf 9346855575561)) (node (lf 11953940559313576148996) (lf 9076843028238220197958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104664576213) (lf 138550680248374)) (node (node (lf 1368103) (lf 1130533259848810532) (lf 1368103) (lf 1368103)) (lf 16040648847) (lf 210015244697662) (lf 9371846788543219826704)) (node (node (lf 7449468943) (lf 1130538759688732742) (lf 7449468943) (lf 7449468943)) (lf 1843423) (lf 3326247) (lf 1144037461929738280))) (node (node (node (lf 4765048839) (lf 1117015867252473942) (lf 4765048839) (lf 4765048839)) (node (lf 2056383) (lf 936838887815544854) (lf 2056383) (lf 2056383)) (lf 16040960235) (lf 138551552622622)) (node (node (lf 3556941843) (lf 1044920335231418382) (lf 3556941843) (lf 3556941843)) (lf 14430052551) (lf 66528440148023) (lf 123159665205334)) (node (node (lf 8486322024707295297670) (lf 1062940781927301158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709085556881) (lf 141304224555201) (lf 7379454321087469649950)) (node (node (lf 385065) (lf 1071984265065775208) (lf 385065) (lf 385065)) (lf 1892547) (lf 3522881) (lf 123158993928236))) (node (node (node (lf 1155085) (lf 16844783624) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 7674728330355460833316) (lf 12685058221) (lf 12685058221)) (lf 1957999) (lf 112161730093100)) (node (node (lf 12819095695) (lf 138004279394324) (lf 12819095695) (lf 12819095695)) (lf 114912455614661) (lf 9372063017957968232630) (lf 1008898685171728400)) (node (node (lf 57727112224777) (lf 129752774836280) (lf 57727112224777) (lf 57727112224777)) (lf 1108007568553951430) (lf 3227913) (lf 6420241649148895789096)) (node (node (lf 16308920467) (lf 1108016360619688046) (lf 16308920467) (lf 16308920467)) (lf 7852564549) (lf 3195235) (lf 1008911881324724270)))) (node (node (node (node (lf 1597579) (lf 1008916279908171830) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855654) (lf 114354578456584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7986798663) (lf 3441023)) (node (node (lf 81604190059559036492267526) (lf 85221546557452) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1581121) (lf 8560181070686570725444) (lf 1581121) (lf 1581121)) (lf 860241) (lf 123158389964846)) (node (node (lf 99517413531813) (lf 747687708499165220) (lf 99517413531813) (lf 99517413531813)) (lf 130305886822541) (lf 16712114409) (lf 1008906381753237520)) (node (node (lf 3020201997) (lf 140750642962500) (lf 3020201997) (lf 3020201997)) (lf 1826971) (lf 3490079) (lf 1135007172930224168))) (node (node (node (lf 13221798021) (lf 9371909865326282195008) (lf 13221798021) (lf 13221798021)) (node (lf 11511056563710617616424) (lf 140753058463752) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 108807751456828358694338600) (lf 112163273441296)) (node (node (lf 44531361898505) (lf 1098963530625744908) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111478853765) (lf 1153049061915164752) (lf 117111478853765) (lf 117111478853765)) (lf 139104933028021) (lf 123158188548160)) (node (node (lf 88859811120685952352403462) (lf 140748495478820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1071971074081079438) (lf 9445881521099734106334) (lf 1117004867438575632)) (node (node (lf 131404458745999) (lf 1130531063778312272) (lf 131404458745999) (lf 131404458745999)) (lf 843877) (lf 3359031) (lf 7379508371979579588652))) (node (node (node (lf 108862792384647) (lf 1144050659827368056) (lf 108862792384647) (lf 108862792384647)) (node (lf 1400987) (lf 1044949469739221014) (lf 1400987) (lf 1400987)) (lf 139104127639757) (lf 864783498371137576)) (node (node (lf 47830836371475) (lf 1071941932995690510) (lf 47830836371475) (lf 47830836371475)) (lf 8486466154191170060422) (lf 140204444672243) (lf 139653010448510)) (node (node (lf 22542605918217) (lf 1107976778201088038) (lf 22542605918217) (lf 22542605918217)) (lf 14295916691) (lf 3162371) (lf 6715398556030482104350)) (node (node (lf 532525) (lf 1108013062084804712) (lf 532525) (lf 532525)) (lf 1925283) (lf 3227973) (lf 1117015864433901612))) (node (node (node (lf 112709673787531) (lf 138001997414408) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362592311) (lf 8781587017975575740452) (lf 4362592311) (lf 4362592311)) (lf 17114718443) (lf 123158389948460)) (node (node (lf 1843359) (lf 17181925396) (lf 1843359) (lf 1843359)) (lf 128107132035271) (lf 2039929) (lf 7379472327789397770256)) (node (node (lf 57728185999369) (lf 138005219033144) (lf 57728185999369) (lf 57728185999369)) (lf 1761493) (lf 3195149) (lf 918828893258219560)) (node (node (lf 31339638464533) (lf 1130538762775740532) (lf 31339638464533) (lf 31339638464533)) (lf 16443580645) (lf 3309929) (lf 1117015864568119342))))) (node (node (node (node (node (lf 286739) (lf 9150404814656219037748) (lf 286739) (lf 286739)) (node (lf 103366241173668) (lf 107756703105032) (lf 103366241173668) (lf 103366241173668)) (lf 15906676901) (lf 3252619)) (node (node (lf 112711552835717) (lf 129752774836232) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243487) (lf 1062940778772758566) (lf 4228243487) (lf 4228243487)) (lf 16040911023) (lf 819750794189783086)) (node (node (lf 303139) (lf 107762541953046) (lf 303139) (lf 303139)) (lf 15638077641) (lf 1693419988264583272) (lf 7084333429808762830864)) (node (node (lf 127554691580068) (lf 1130517868833275972) (lf 127554691580068) (lf 127554691580068)) (lf 15101239497) (lf 3195157) (lf 6715398561528040243240))) (node (node (node (lf 1409359877) (lf 1144037462869262390) (lf 1409359877) (lf 1409359877)) (node (lf 135252212596902) (lf 1044942872669356040) (lf 135252212596902) (lf 135252212596902)) (lf 15638257863) (lf 774708755769425936)) (node (node (lf 9731956871) (lf 85221546852364) (lf 9731956871) (lf 9731956871)) (node (lf 581699) (lf 1153035866970128452) (lf 581699) (lf 581699)) (lf 16443662515) (lf 123157383241780)) (node (node (lf 125905424130181) (lf 891802896575283236) (lf 125905424130181) (lf 125905424130181)) (lf 16040730823) (lf 2056427) (lf 1008911879311458320)) (node (node (lf 846771849111306380) (lf 1130531063107223622) (lf 846771849111306380) (lf 846771849111306380)) (lf 1126021966727823514) (lf 3309861) (lf 9150485872852442087464))) (node (node (node (lf 2617319431) (lf 138553499123784) (lf 2617319431) (lf 2617319431)) (node (lf 1564861) (lf 9076861010750892507148) (lf 1564861) (lf 1564861)) (lf 1117020816129425608) (lf 138551552507920)) (node (node (lf 9731956877) (lf 738675560569667598) (lf 9731956877) (lf 9731956877)) (node (lf 8412670170696942895236) (lf 9076870070726705397868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104664330421) (lf 123158725681224)) (node (node (lf 127005875314855) (lf 1130511269750145062) (lf 127005875314855) (lf 127005875314855)) (lf 5436416017) (lf 141304359002337) (lf 1008923973939544080)) (node (node (lf 1071961176664227982) (lf 1098992668690514000) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1892581) (lf 3309881) (lf 7896071249239915102252))) (node (node (node (lf 9740205152082650513412) (lf 10402037768) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362575917) (lf 7674593222366639472676) (lf 4362575917) (lf 4362575917)) (lf 130307497500845) (lf 138549740724264)) (node (node (lf 1302683) (lf 137999715434516) (lf 1302683) (lf 1302683)) (lf 57729796874311) (lf 136905775308983) (lf 7895918111459421437968)) (node (node (lf 57728185999399) (lf 138001863180344) (lf 57728185999399) (lf 57728185999399)) (lf 134154714497220) (lf 3293443) (lf 7379562407478526738462)) (node (node (lf 11215908652483279650832) (lf 1099008061853302892) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 7315726437) (lf 3211591) (lf 7379517380278345973806)))) (node (node (node (node (lf 1204357) (lf 1008923976355463220) (lf 1204357) (lf 1204357)) (node (lf 1098981675319574692) (lf 90163711868936) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1892455) (lf 3449251)) (node (node (lf 918828891447050372) (lf 134150821412872) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953575599) (lf 936856480001851448) (lf 12953575599) (lf 12953575599)) (lf 7449976913) (lf 900815593925050414)) (node (node (lf 1368227) (lf 127553751547926) (lf 1368227) (lf 1368227)) (lf 1925323) (lf 136905775554793) (lf 1008901983706660880)) (node (node (lf 3154485291) (lf 1130533261996294212) (lf 3154485291) (lf 3154485291)) (lf 16711950537) (lf 3277079) (lf 7379508369780556333096))) (node (node (node (lf 2483134469) (lf 963882483328925760) (lf 2483134469) (lf 2483134469)) (node (lf 66524279136309) (lf 1044943972181000200) (lf 66524279136309) (lf 66524279136309)) (lf 16040911015) (lf 819734300642795536)) (node (node (lf 11745353871) (lf 936833944040112140) (lf 11745353871) (lf 11745353871)) (node (lf 1728707) (lf 8560226107782356140102) (lf 1728707) (lf 1728707)) (lf 13724918087124272316468) (lf 963877534855512118)) (node (node (lf 8412490009117514285188) (lf 1044925283906158628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729743) (lf 1153060609606910140) (lf 1008916277358034960)) (node (node (lf 3154468879) (lf 1130534361642156102) (lf 3154468879) (lf 3154468879)) (lf 17114587351) (lf 3227943) (lf 138552156684328))) (node (node (node (lf 4764852231) (lf 139653010784382) (lf 4764852231) (lf 4764852231)) (node (lf 1564851) (lf 1153052356020912142) (lf 1564851) (lf 1564851)) (lf 1117020816129196200) (lf 112163273555998)) (node (node (lf 114358941237388) (lf 891797947900542990) (lf 114358941237388) (lf 114358941237388)) (lf 12027736542807803314182) (lf 2023543) (lf 16913105091)) (node (node (lf 8486322024707362447522) (lf 1130517866820010022) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 14027399313) (lf 141304358772929) (lf 138553498664976)) (node (node (lf 3154485265) (lf 140754334384208) (lf 3154485265) (lf 3154485265)) (lf 1876131) (lf 3350935) (lf 1008916279237083180))) (node (node (node (lf 2885804043) (lf 91269867290632) (lf 2885804043) (lf 2885804043)) (node (lf 12953559221) (lf 1044925280483213348) (lf 12953559221) (lf 12953559221)) (lf 1067481769849749676) (lf 819749701120606252)) (node (node (lf 1302559) (lf 108862053597204) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 140204310323383) (lf 7379454313390888255504)) (node (node (lf 7046766629) (lf 138002668585016) (lf 7046766629) (lf 7046766629)) (lf 14967038151) (lf 3547567) (lf 1117015863494377502)) (node (node (lf 16308936883) (lf 140753327317100) (lf 16308936883) (lf 16308936883)) (lf 7852630117) (lf 3342663) (lf 9371765740242601426990)))) (node (node (node (node (lf 1335431) (lf 7379562420672666271798) (lf 1335431) (lf 1335431)) (node (lf 65424767508519) (lf 1062940778772611080) (lf 65424767508519) (lf 65424767508519)) (lf 7986864231) (lf 3359103)) (node (node (lf 17043571204103) (lf 17181138952) (lf 17043571204103) (lf 17043571204103)) (node (lf 17114325175) (lf 1071971067906097208) (lf 17114325175) (lf 17114325175)) (lf 909393) (lf 123156979630115)) (node (node (lf 88253503491431971867082756) (lf 138004682096662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130306155323589) (lf 16712130793) (lf 7379517363785671557136)) (node (node (lf 15772016811) (lf 1130537660042870852) (lf 15772016811) (lf 15772016811)) (lf 1827027) (lf 3359007) (lf 7379517376979811090472))) (node (node (node (lf 4630814725) (lf 138552693751872) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023605) (lf 1107999865461932040) (lf 66524816023605) (lf 66524816023605)) (lf 1908841) (lf 900799095143424016)) (node (node (lf 1140973581) (lf 1130533258238197772) (lf 1140973581) (lf 1140973581)) (node (lf 11953940559313576148996) (lf 1153049061244076102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104664576181) (lf 1144021519950659638)) (node (node (lf 88858040197222780681601030) (lf 1071946881670430756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16040845455) (lf 210015244632126) (lf 116561923932176)) (node (node (lf 61026049777679) (lf 140750777180230) (lf 61026049777679) (lf 61026049777679)) (lf 17248821457) (lf 3195179) (lf 9372062974519473537064))) (node (node (node (lf 11208351879) (lf 138553499238486) (lf 11208351879) (lf 11208351879)) (node (lf 1466539) (lf 891803990382395414) (lf 1466539) (lf 1466539)) (lf 16040943819) (lf 774711505823563816)) (node (node (lf 3556941829) (lf 1130531059349127182) (lf 3556941829) (lf 3556941829)) (lf 13490512007) (lf 69826975031351) (lf 136354475827320)) (node (node (lf 1384489) (lf 1130533259983028262) (lf 1384489) (lf 1384489)) (lf 1008921229187940496) (lf 1157564759124410592) (lf 1008898686111252510)) (node (node (lf 532527) (lf 1130534363923857512) (lf 532527) (lf 532527)) (lf 1892515) (lf 3547567) (lf 1117004869317623852))) (node (node (node (lf 1140957195) (lf 107762541953032) (lf 1140957195) (lf 1140957195)) (node (lf 16980091061) (lf 7674737337554715590692) (lf 16980091061) (lf 16980091061)) (lf 8523735147) (lf 112163273670700)) (node (node (lf 999903581552459918) (lf 129752774836244) (lf 999903581552459918) (lf 999903581552459918)) (lf 13490512069) (lf 9150697582724241866934) (lf 6420241635954756255760)) (node (node (lf 3825541129) (lf 130852286480440) (lf 3825541129) (lf 3825541129)) (lf 15101255893) (lf 3260681) (lf 6641602578033813061672)) (node (node (lf 8929043885775664726162) (lf 1130538762373087342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852564517) (lf 3342691) (lf 123158993944622)))) (node (node (node (node (lf 1335443) (lf 123158994010166) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855638) (lf 127550328602632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986798631) (lf 3506559)) (node (node (lf 9961376916589078724614) (lf 85221546573836) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1441187619047702584) (lf 9076689904751377694788) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990771) (lf 1116988376039227438)) (node (node (lf 95119098552453) (lf 1130494776941264932) (lf 95119098552453) (lf 95119098552453)) (lf 1062963875027697860) (lf 17249018089) (lf 9150404794865009737744)) (node (node (lf 7315234853) (lf 140754334285892) (lf 7315234853) (lf 7315234853)) (lf 2056403) (lf 3178789) (lf 9371765736944066543656))) (node (node (node (lf 107763146522757) (lf 1117015865776078912) (lf 107763146522757) (lf 107763146522757)) (node (lf 11511308765289750364200) (lf 1108015258624950280) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 136904835915945) (lf 116559172468752)) (node (node (lf 1140957193) (lf 140747891376140) (lf 1140957193) (lf 1140957193)) (node (lf 117111747289221) (lf 9076861048134287851600) (lf 117111747289221) (lf 117111747289221)) (lf 136905641205941) (lf 123158390112320)) (node (node (lf 100617059377319) (lf 140754334023716) (lf 100617059377319) (lf 100617059377319)) (lf 1071978771065159822) (lf 9445881521099734106302) (lf 138552156487696)) (node (node (lf 855780147877691534) (lf 1062963871671484496) (lf 855780147877691534) (lf 855780147877691534)) (lf 827427) (lf 3424567) (lf 918833291573231660))) (node (node (node (lf 40133315338247) (lf 139654889996414) (lf 40133315338247) (lf 40133315338247)) (node (lf 2056363) (lf 140751447654422) (lf 2056363) (lf 2056363)) (lf 139104127639725) (lf 900812295390167080)) (node (node (lf 30238650327047) (lf 1130534357884059662) (lf 30238650327047) (lf 30238650327047)) (lf 1646665) (lf 136905775538359) (lf 139653010710654)) (node (node (lf 3825541159) (lf 1130538757541249062) (lf 3825541159) (lf 3825541159)) (lf 14430134419) (lf 3195139) (lf 7379481342685233922078)) (node (node (lf 368657) (lf 1130538761970434152) (lf 368657) (lf 368657)) (lf 1990851) (lf 3260741) (lf 138553498894380))) (node (node (node (lf 112711552835723) (lf 114359611817992) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362592287) (lf 9002947946860493013028) (lf 4362592287) (lf 4362592287)) (lf 140203773485231) (lf 138550009159724)) (node (node (lf 1581201) (lf 90170355646486) (lf 1581201) (lf 1581201)) (lf 15638012103) (lf 66528440393833) (lf 918828891647606800)) (node (node (lf 128104447402149) (lf 17181925432) (lf 128104447402149) (lf 128104447402149)) (lf 16711950551) (lf 3244301) (lf 1008900885805629480)) (node (node (lf 64325255864357) (lf 140754334679156) (lf 64325255864357) (lf 64325255864357)) (lf 15638241477) (lf 3285391) (lf 138553498910766))))))
set_option maxRecDepth 524288 in
private def p21137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1094166815101762e24524437b88322cfa166c0b3017602fc5248a43172a29ec212810f17160124109813f14aa13e407780670ae218442c682cd01c5090653c824117620efc1de8b8515020dec5338a6d008e085c59c43ef8b5618442b8806886f710a41f78a7b168e2e5c1bd8a76977f2a0c53a851907ea29fa1bdc2ab125a24ac17f851d05ba29fc1d6836d06f60fd453a8b17177b0c4c1d34b85970a2d1a5ddc049167d2eb626e83e287df2d1c1f78bac968f0f945a3842705fe111a5dcc3bd165d2d1e53b8049077a2d1a5cbc3bd172d09065d88240976f0be422546098b9e182a26dc41d054e2d741b585ed09b617c430445e187f6055c2244153821e054a2b4c5690bc12ed62b980629767147c5414bb182ee29b25d7c5e716812e960248b8d00c5090653c8ba504812eb653f851915052e9e0848047168b107c5a2406b88aa11ba034c069000201aa5cdc2f9088d0ad615282b4848309045338a6d14ee10840248b9314a9090653c824114ee2e5428b8b9a848329e4214824114ee012415383fb172a01942b986130bb62e9a5d5c19908dd2e7e5ca83fb047e07e45cf8a7f040229425cfc4a3173d2ea62148b9509fa0a9c1fd8ba7964a2e625b7cb6f08d5090653c8ba504812cce59985da974b29540228069174315c4308858d17412e8e084841f043604ea5d0c42705560bfc16e8371150229545d0821914d92e8621382ab05fe0b7452a804506d213d607282cd81a22942120ca7b14ee29e40248b9500ca15e42f885b309ea084c5ce8a670852090427e857b0b9e17bc1538a5516ba2a045cb841914fa2a0c29c8ba1027e11241e582cc97430a9c24583d9059b0b341b484f0973f13341b28b98973b0424210813a89eb090427e8049172a01942bd85cf0bde0a9c52a8b5d09ea2a025b4cb6914f909065ca824117372a0420e8b2e97330adc53a424180922e5403285790be2171c2bd85cf0bde145c27a821314da090414e8b97083229f454183bb0a7215625cbcb95165d13d61538a83172e106453e853909ea0da41664b97854e0b441b484f50a722e1a5cac02714a12e4e084821516732ce40344b91836204e25c7c04900d22e362bd85cf0bde2d025c5c155171306ec5c3c49114f92e162898a828c0f085428282010122181a5c1c00b003210241b282c697032db40334b7f8c222df62b8806696f717c42d94b7987b2122a15ac02b05692dde1f3843c96eb10f45b9cb3f164217e25b8c1b302712dbe1ec84c896db15ec2e785ef167d2dae10080d896d314e45414b67854e0b32406ca81055624b449583ad06da0e141be880d08122d9c160480d94a229fc1068501040220325b3c30b074d2d96251840907c517ae5ae85eb01c92d8e015806696c3086c3034b5f8052009452145eb96ae17aa5aec41d06d60b425aacb55009217f45adc067045317c42bc4227844e093c1144b5987fa147422645c1820e1702303c10916b116be2d785858c0e16125acc41500a204ea5abc5ff0b1d0846091820d842209241064ae780b62b9a57bc29b15ed11ce18183ff088d11c6185833a879311cc1e4847096ab104c21e4b53881a04ca5a8c07101112d3e25184ca952f0a541104a9587c20082246ca93152e123454a41a38c22179459f4119820e00bc0d1811889f301c405844f589ea0f4c27c45d7851e2be22e6c621048a175c2e6460f843e18742dfc60f0b7d2d36075808a96970d6c2554b498a72122a5a3cb3f165a01a2597c049165d2d1610b813a9687005c1f14b4188422cfe15382ce967b092c12e81a69677043c21783e2967304ec59bc5d50ae12cd603285a18b422cce30985728b73181c2dc4b318baa17e2597c2a7059e0194596c5e50c2215c2595c2f305ce21f2594c193037d23ee4bd81fd11f52c9e1f1852509520e9a592c305088d183621184488adb15b43064b23854a0ad2590c6110bc92c7e1d283208f2f085c3cb4b1d820e0462252c52509492c6e15283eb05da0ad2252c4a5074d17060fe83ed0066046a048c23f0b5618442e0408d898e14b2006c08d001a024215cc2b90641153e26184b507c514be29182930756153c2a0842b04e614bc22a856096330eac291854f0526150a2b0c5210a5a14bc251840307c5157e00485610abd0e5e29184dd0a820e5c2554b1787fe0b0258ac40102fe112a589c3ed02312c461b882dc86c70d8c1d34b0f83e6098a586c2ab05fa109c16e45c3960a170a2e2c5ff0b89180e154810d007a00822b4c5690c052c2e46f88dd074d2c26206803d05892c1e2f885e0960b184c2d045a9894613da2b5c56b0b5101ce075807296070c2c1a5832095ff0ca457f4b0188ea071257fc32703892bf6087815495f702bc57cc19303892bde29183b10912150a57ac10f086a0552579c54b0a9a15144204af18bba15fe303857e8b13162406c4aef8bfe1622576c27715d714842974ae98c26176a573c43502a52b962f085f10b4d14fe291853e95c707940eb870895c3064c0e04467884a111a228c19308ce04840d4444f889e0f1c2284adf8222044c1314add832606aa56dc52104f211a429845958c2a165256cc11d04ea069a56bc2ad055e0e9a56ac1eb15a7064c13a82628dfb07740f286fc95a3167c2eac6110b5515be2b785d4959f17442cbc6190b2d17ce30f859d8be6167230bc6190c2d2b3622c825d074d) (ReplayFast.packedGroup 6 0x1702303c2a9162d18162148b1481a703a406944ab8a4a12aa29ec5230a79150629185408a87148c2a14151821e05420a7c10f029d04ce086813282630434098412d821a04b2097c10d025d0b0e15482c285930aa416444598a4e1162296c5210a5914ae290852a85bb0aac16e41f7822607da1b0c2af06c103de07380f68a63148429842c585520b12160c2a90581180602d8af48bff0aa458445f586320b122f2c25704a2088a2edc06d01410b3620282cc8b6b0a5456a45ab8b9e16d22c5c30b064511ee215847a8b13059c2818b45166210f22bcc30b067103be07781048277042409d447b8a7213c220bc0b500c90e0e2098b3e8007000c03242f7804e019a055c0ab00410b3e0848b7081230bdc1c282f7059e28445288395004e29b4155809102f62954022841705e229d41c182dd085a11ea20bc2ab012205ec03385790be216cc24a841714fa10b416e44178122016c02c8a670b92292217bca1101220bdc1788a7505be0b3c536841706e2203220bca1101220bdc1788a7505be0b3c20b817b14a229b4155809114aa0e0c16e8431086a2a04113850304321e6a1c1c09100b62e0c533860714fd0bde5088417059e2944536809102f60e0c52a8027012205ec02280670ae6184c2ed858b14ce162417b8a75056f0a941f582b68b17024420a85790be216cc2d5858a8b9310545c8438387060dc43d38503150116ae048833508f5162e5c88a48859f0b3c53b439988262dca167ca11009202441758413054e0e64167458981221e9c282850314fe2a0454184a3086613c429c847b892a29f220bc091086e062a1ccc09105d605ec2f286110ae22d1a1a0c5ab0c220b1e2b8806082ab02ec030409194f22ecc1cc8a6714da284402382c714f2055402c834107fa29fc20b8a810122294220bca7907f629ec1e58a6d14aa0e6453382151492059402382c7084e0dc4278853316d2042420d81b708a604ec2c5847a82ab0e645338a6d142229e416384270556055416f82dd06d22e1420b8a7f0b0e2c44540458782ca011c20f85010c11105e163815505be29e4213839907fa060422643998b92284453c82c700b629540228a6d16222a0410c842702aa0b7c15582dd172a0da40bb834107ca0ffc1fe83fb14ea29fc53d82a5094214040038a7d066a292405d80610ae6184c2c3858914a1001e20b8006868329e4163815505be109c22340918402140404842c78b920b1a19ec33d07320d022e4cbb314f112be1fa84ae8123059410b80911689164605085818c221602163c2c714ed162e2da85cf0c0116261fe8a7f07fe29d401a8588858f162c1638a108b1f0ec456b42c794ce29b402a815505be29e4172818114ea0ffc226842515020b1c52a458b942229e42148ba102a9136630c85c90489001e22984d90c0a182c30985cf0bea16441e2800701c90b1e10c836b083a055416f8a7905ca2e540bb8a7505520ffc2c582c70076294452180d1017e0394030858f0bfe15da2c5c21906ca2dac53f858b094214042e7860b09b12e861728a75164b0ffc5924b6b86ca294453f858981a22daa0aac1550b12016c02c8a49142201045338a6d02ca295410a8ba09717109c5c54ba1821202ec0d88069166e04da2c4c1550b1229e25c8c10902c22e425ccc4a309e12e5e1fd806a8bd70ef459f45df8af6173c2f78b668b1b02645974589942229dc52a858d14da01045ca8305072a0e0c1c58a7517422e5453682a7008210a452880d10b122a041b582190bd516265288a6d17322e5c2ef8a7f0bfe08042c44b99972e29fc1fa82b6972f0ff425184cd099213dc0f58277040d163652a8a1114da29dc2c68b9914da01045ca8b971743299c0b28b9b80ce2cdc5734b99808229545cd8a6708520a9c5ca80630ae615ec30985cf0bb617bc5ae8a810a2e11341f283ff17312e6e0b2842117252e5e02b8b9695cf08545ce458d80822954153815714222e54033857b0b9e17bc5ae8a810ae6184c2c38a6d14a2034406c8517084a08042c6415582aa2842496c10f15cd24ae2d780a08c132d1425084d90c1216d22c6ca7f07fa111a27ac2a9058d0efe59f8333814216142f4432f8bb6184c02a8bae848318442c6415594f209045d08a6d02ee2e540aa83bf077a0cbc533804700ce15e42f885b3170a04ea197c4f5176205540878b97125a24ac0388333065e2e6c5df44f582aa2ec45ca842705560f9417f8b1105ba11345408a5506d2055c022821900ce15c4308858d09e90b36154803b05992ec60f18a7702aa01241de8b9517012ea6185833e968b04245a241559506147c0aa4ba1817e290a5cfc0d101c905560f18155008a29520aacb9500ce05545d08a7697370aac1ff803b05f20b1c010835d074d2e5e05d8a48971b0f541eb802097130a9c10d8b5d173a2dee5bd85ec82ab0554540804916fe17943088571172a01240334b7f883a2cfa0aac1551711171e15583fb00760be4166c31d058905565ca8b7f14da02ec52482cd0092019c0878049054e10942bd85cf0bde171c0aa81bb14fa106416745c78af217c42e385730c26176c153821317522e7a5c5c3ff17350b361668b89962229da5c3c3ad074d2e1610a8a54859b0b345bfca67008e2e345a3cb9500cd2ce65a08b7f0bc90b3653d82cd14ee02ec5248335170d2c46155842505fe2c42166c10f14f6)) (q (ReplayFast.packedGroup 6 0x294c0138ac701c6290c544804717262ce2565cac701c6290c5734ac9881a0c045ea4a4380ae290a11ec21504792ab6036813714c70274526c0db0abd06e62b885d50b91038e5268a3f008606e45448a53004e2a640b28aad157e02f40308a63013715c412085d50ae6042409d821501a20f0409b809b01c5045e0fe8116955b294c51f8a9903722a240b28027149a010c56380bb00c215c42ea8a7f08422f4a1f2c40d16b90dbe0b683f7040601842d0811a837306e45618a4d158e10bc1f28aad15320dbc54283050c090dbe523836e87cb06e45618a3f149a02ec02183e515922a6451f802b158e05dc5e38573160a2f1454284010c0a05fc1ca860c87cb06e45618a4d158e10bc54c83e502fe2a141b781b915860f940bf8a851532291e0fe8a5287cb2b1c1fe83e493db05fc09845b58a3a111a1b7ca3f02ee00a405d804300c215cc5828bc5159215c4590811b077a0fe4556836f179e2b2a1b7ca3f00860be416f836e87cb2ecc30641b9949a2bbc5e48a3f02f602ec034857315d22b1c21789ed13d606e45298027148e2a1401c83e5026204bc2da805b16f6104c55c45b582a216d40a94b7b979228fc02d8b2f1571291e51f8bc902f602ec0348573160a05cc54c41b9947e02ec51f817b179201a42b98b05148e2f64542802515d22b1c21783e517c22dec1238251037206ac0a8800b025d2dee5e48a3f148e00941f28ac7085e2f8c556803d025e09d45bd81ab029e095c1124be397920ada5f0cae9147e00941f28131007a0adc55643e587ca10345918aac979328fc1758bc915712f6e114806095df2f6c5778ab897bf02ec5974bdd81762f425edca3f05d6104c526804301762db40ab8069147d2f265638bc9147d2f661f68b8897af00945974bb1947e0b7c1728bb108952f4e1938ab897930bcc1938abe882f0094021841696e302fc0344b5d807a13d21b7cb3f15710db61b7836d074d036606c811a96ab0bd45ea4ac796ba28fc5aa80c5157e02fc5238bcb155a00ac5e4832915722dc4563841900922e4c5c041a38346167a5e5c3ff06062f525aacbc917262b1c51f89ed13d62f2c55c804917a62dc41728a47155a00945298bd70ae615c458285d5059e2a2402b8b55150a067408b81fd15312f5e51f8a47004a01825e9cac717962ae45c98bd316822a225e9cbd3155a2b1c5e58ab9083228fc5e48b9313da27ac02b8b55150a00a45974b55807a2d525eac03b0be92f4e5638bcb1572106451f8b9317a300ac5974bcb97922b1c1948bca96ab05fc5aa42cf88360b3a5e4ca4d153228fc5e48bcd804e294a5e4cbc9148e28fc05d8ac700862e4c5e385730ae22c142ea8b2117a22a242148bd315722f343028acb150a2f3c5e28ac897a72dc41bd4bd1883617da5e2c1ff17892f3e1fe8519088d2f3656382fd1797125c55f4bc9947e02ec56381b500862e4c012806d0b222f1e0308a3e975f106c01280b5175d2f161fb811a978710645e0c2e5167d2efe1fc8b228b87106401280c1165d0c3618684588b4b170c11f40d98b4a03625b8ca3f16e20b9401d8aac976714645654bb187fe2ab25d7c1b71743019459b81388b2316442b84b9d85f20b125cac43502a12cb65968b3e96e328fc16f82e905ca2dc25c8c04317212e4e54c8177147d2e461bd8b2d965a018a573cae715112e26017819d16392e1e01a81fd023504ee028821502752e16205813096f709d456e4b75880204ba5b9c359170d2bbe24e849515de2afa5b8cabf155a0ffc2fa4b6b8846111a5aecb5d15852da61fc8b65963a2b945914b5d892a2b1a5aac4290802054c0a881310b6a04ba5a9c40d02612d2e206812e95df0c9c56345a595de16925a3c41502d204e25a0c42100aa06cc5284a438376290a071c0d101c52cc625883e296370a341514333809e0dec0da8332963312740484b17873a0e9419d4b1588260fac5ba45cb82be172a578c3f100da00c40d0807915e22c8a589c42307f61122584c30b063d2bd6251850d08f52b9e59085c08be311542f84ad587d2141421e4acd80622c6a541c3f516452a062c180a094ff06c409c45638ac602822d7c1b10b5d24ae49581368e5b1c5c070872c94df10942878b9894932924537816314c929f61de8b228ac716142b14a7b8846112a53cc92712520e9a2f5c5eb164529de1fd844a94eb14741b34a6d809a06c420a81388f4f17045bd87a694d3013c52a4a5194a21702533c4410a2e147425583e294ab170421081b114a116be05085af027129462f785ab027129260bc815f14d1290e21781509423147c592480d886a0b7230cc42705b9026e04d855e8c2b0bac5aa461382ca2e4a2c4c4150b11136e02984da8c23149c56645f5855217d22e4c0430b91161e10b85868bef011c5c845f185522d922f6c0551711173e1538b5c8b97015457345bd820e2c4a046c521011914be2978b18822f041c08b411b820e046a159c2a5056504f6084813c826f042409b42d1854e0b4209cc10902710b4e15382d28af7173c2bd45678be2159a2dbc5f10bd9091630a82448afb18642de41918c2606422b2c6130af91576308855c878b17dc1e242458b9609120c8c5b7032100262b280088ac7158c004455d8aba00222b3c56700110dee027837a8f4f01545ce460b821a2d4a304c525169504661f981188b8301545a0417382e6) (q (ReplayFast.packedGroup 6 0x92c12e81ab074a03a407581e70b7206043018401064a1e0c3c047d9860e111a3c1c7d3071614745b54781874a0c9412585310fb11df65918b3300c916e60f381a10f7e092c12e81ab0b72300c3be83fd16f624f23bec24b0a621e0a2dcc24b04ba06ac1d280e901d6180c19285b9034225040b0877c8b7306840bb877c83cf06843df8a55049609740d583a501d203ac4fc81771422079c30183250ef9079e2118151035a054c0bb80bf0342092c12c8c0f127a15d452389390b7208243c081e7046e1dda508c9f90f7e02fc0d08a55004605fc508832b09360242508c8c700da28442b9856500f128460bb802302a924e627e81770426303c2bb85c511ca08fc100893d0a3224e24fcc9f902fe24824fcc7bf017e03a40758a431242180c30282df11962bc44b247bf8f7e27e40bb849112ed1efe3df89f98922222a3ebc877007a21b23dfc25d04a61efc0e081c514aa008c60a87d707e61264248849b13aa22e44fc89c308520ca44d6804917620b945088990982b097412987bf0382092c0d583a501d203ac301832509223052608c8a905ca304260ac8b903421df40bf849913a9304e19489c2982322a445582ef065222ba3ebc491126d1efe52a87bf09221f5a607c0bf0046018402288fe981b249417289268faf2fec49b888b1172008c0b681190b46169c2bf8229117202fc00288b88f8b055c1d2839d074205540308b0b00920ca44d6400580f2001403047bf94aa092c12e81ab074a03a40758603064a124445c888b034202fc37f8c0d02461efc3e980ff071a1f143eb823712ed30363be816102f625644ea842902a1302e1b8822494ab092c12e81ab01d203ac52a8c0d021a180c6028021181e30440d08c0a98230e94192825d04a6278c60881c112aa06cc3494c1182fe12544e84c0f849609740d58c0d01d603a41d2860318293036125825d035630345fd86749817124445c4bfb98162fec45a4c0d94aa092c12e81ab074a03a412980eb06460c941548021021e07045fe8bff0cd6302c60988b4981706740d0893297ff2ffc0da81b112b12ffe1d2839d074223240d98b0a97fb03ac073834d01612956125825d03560e94074825301d62ff45ff8c0b037e303c608810d0c06008419282ab181a229444d88a91156013452a82e510c13046129824b04ba06ac5fe8c0b037e2ffc1d280e901d6304c0d08c1100420aa460ac3250ce9304e452889b114206c40cf866a9823094c125825d03562ff460581bf17fe06843358c11181a0d340ec86269823092c12e81ab074a0c8c33a4c0f97fa303c0d081d50cd5301607480eb1809303e0ab8c0e98172ffc125825d03560e9419583231815303e452815902c622845ba88b09817302c606c1a10ce9302e1958c09893622ba603cb3700c93016097810d079a008233bc27f053d19d607480eb0cea19dc0104c03980605640b6886e980724740b0886c97ff092c12e81ab01d203ac5ff8021116a0434499819d0cea22d40868933033a0e94191834d0656189c05b88d897ff092c12e81ab17fa22d41d282a9064a2ffc499819d0ced2ffe4aa82ab13521084154898d00620f340978157110e02fc1728b2e97fb03a4075810f00420aa415583cd17fa22d44c689a900622ffc499812f02ae05fc44389d1017e0bc4600c413165d2ffe5ff816d110d2ffe154898d07f200c415589a9110e0b945ff4bfd874a0aa41928bfd033e19da5ffc04917612ff61e68bfd034219da5fec8a1025e05fc24c88b08cd703a4075866b0cd200825fdc19f11412fe603381550092226c19488aa811b09dc0464bf7827e06225fac2a9055a0c7a551c4b7098a0f8a51ac3d3078e1332128caa3146a0b9455741c7828206020e1c1c704a2070a5f9c13f17e317940e04bef8756152c14d854286230a2c29b4073862201ca5bcc3d316f12fb626981e90b9a14d2254c4a906c12c060498b00867b050401042db85b60cf22a8c55117d712f42964be9850214d203dc08100f52f9e0c980a909120a6c0e24be5823a081a5f1c429088d2f8623c853680f701ec0104bd383d6082a5e6c40509e92f2609a821c8b3716fc2cd4bc7885e053a5dbc35d01a52e4e268853495cf14a40d44ac7895a082a561c0570041295e1e58a56957f0a2c29a85f301e52ae6070821e9533135c29a4a5787b211aa50ac4cf0449282609f81be940b1004096405194ae014402a80531409014652b8a1500a2282252bc045008e012452b4a8987f22e22542c16b1711294e1ff8bb68b4b2f140ff85a4948f0ff45bd41558086055251fcb870b4201a2071ca3f179a291c56380e3066a2ae451f832b157e0ba45738b93178d291e56380e3066a2ae451f832b157e0ba45738ac314a62e4c2b98571160a2c842e08b3f15120ef40bf8a85153200a4523811a978f03140324bb3884204e25d8cb89017e2cd2577c3bd02712b9e56380e315ce28fa561c0e3158e28fc5618ae780922b9a561c0e3158e2b9c51f8bcd147e2b0c175841316da2e4c0338a3e959700a405f8b3517b1294e0718ac7066a2bbc51f8a53150a00a456380e314862a240238b9316fa2b2c55c4b7b884614642244b5d87561502565cacb15df038c5638a3f066a2ae41758ac3158e108c5d84a5381c62b1c51f8a5305be0cd455c82eb1586108c200844a94a72b1c0718a5315cf0cd455c4a53947e) (ReplayFast.packedGroup 6 0xa945ec8c1982ee25c25ecc0bf004a012403285710b022c842b9832b11aa2cbc5b3806d013e0f0c2af80dd121d2dee002824b04ba069c2118b7b0a2e1f625bdc423000a11541ce825316f6150428f87d896f7108c5af8b71860e18125afc25d04a6122c19581be8b930464002824b04ba069c20385a30b92220a58cc893183a225a2e4c423080e043422a825304b20e843ec83070a2e112c302889310e6088c5338b7b10dd168e07580e90c060b7c19385a31106108c2dcc4470a3e225a2d1c2df0b460b944d284230b72111a2d1c2df1312108c223851f13390466002825d01d2092c07581190b92168c57e8603034e302257ec32712720bc41758c0e927321ec17188768b47172408c80e901d61f14301893910c221b443f819d005e05bc5ec82e70b4621ec2bf83350562218a49cc0eb01d204643e286030b9205ec17982eb115e2d7c048893913411f163e282f105e626123e2c87f05da21da2e4c5c9023230841798b188b93046416f800504ba092c2e481a718420bc417587c5114222a44558029080a0c5c1608329113a0d94613889b117a010c1b747c582f6092c12c8025017e125449b8991033a2f6420283170582169c47c8365045227cc10787c50f03080c3bb45c98232308407580e90c060bc42c8c4951321046660c817b0f02164408c8025017e30a42e48c01185517266148c190f02164408c817b04ba094c1948aff16e215c42ea824105f6125446e80430b92256421a880d06d2237447c89150b9203444ac80e504262bf2615c495135930a660c87810b22046401280eb01d2180c0bd8c29181e0fac1958327119e105c60fcc1f0ae530a660c87810b22046405f8c2a823303ac07486031152125445c802b023116463c08c19092a30a445088b90052046619388ab02321642618c8a91813101460441198232309a614c4950f0230640bd8025017e30c40bd83a5073a0e841938c29126e2b2c02180cb161530ce1b282c08f031e044e6c49d115d1e061d280eb01d21e043018321000a101c60c802502f630cc22a846b16e215cc574849d130a27345418529138d30ce24e8b19892a270a3c0cc190f022c62618cc0102f60e941ce83a114f22b2c617c045121530b606280bf115d30ae012859098530ca417d825d04a609640e28c270e122ffc21a8afd18162032613c0bb017e226a612c3a5073a0ce260ccc1918431254445433380da02dc1994c19983221dc4308c21182d308e19a80ce984300c4193887b08260fac1958863009e2cfc2f38c1f95d22c8a60ec455085614e4195848b10c606b403680b7009e0efa60dc32b162a013c4314c19800a0974074824b01d6180c0d3849511161154202846f062e305e24e887e982b225c294846c981f0c9c4c04c09862e01aa5fccbf900d22dc406288ae92bb3024217842b12b930264fa843312b12f6e22a8b3a858b10141624a9581d203ac1ef8a94971b101418082c5862e0b125c4c17100cd2dee10b86ac81c7079c0714b2581d203ac5c64a858692112a3ecc3fb0fb12956008801307f609641d087d788aa111c533844a88e70c14125831708e6079c1e480e38a3e14b2002c00501c6221a208c093162d038e002824b04ba06ac52a87d7131a22d401180bf01c627442088a8513520cd4566c49513c52a16178859182f63002208c005049609740d58a550fae263401188b501c62744178817b017e236420b85730ae22ba42ea8acd14da26fc4aa849513c610441938b2f13511046208841313d626a41b882fb1019038e4c680bf127a038c17282ef135226fc193832913c62364489806d036a010c2c88a46927b05dc4ba40e3931a24f44998401150a15cc2b8857715d2175459085c51506279c59280e3135217044aa817f085204b40a981f912ea1136109823f09fa1122071c401084e147417f8b11089a038c0bf8955168a25d2592c04512252a1605f8a84927b05b454485a704522dc40aa82e505de24f23ebc8b5004600f45fd8933110e23dc0b680bf0fae2a164898a47808a018249ec8d913520ca44df47d782da15cc582811712e91efe2d1857f148e0ac603680b700f1001600282b107e3126c43f42b1800a092c12e81ab10c206841d283f105620c941dc87d487e329543df800510c2008c3eb8107127a0c9c43d82a7150a0cac431806d07e12a160278a478656218a508c16b10e524f61f985b5950a21ca1f8c8670b3e1574068886883cf0ff42da40058f7e00140f388ab064e30220f3c0050f7e295449e889b093222c421189f903ce0b944548b250a3e22fa0f3c02301760124032857315d22c141f888a107e6079a1f8c02301d203ac30188a907e22c8a4fcc177114d24f60118119093222c419588af05d224f40ab81611486229249ec04900ca2cbc2b983bd08422c144528a4302fe079e5fd8b1d11410466062832b115d00163df8a55000a079c49e811909320cac46a4119809202fc011849913f2262401e892f02da04645ed85a693f302fc1728af0927b008c19389a502f624f42b9832b02aa233a49ec3e7074a03a41ce83a101d62ba4582811914f2180c4c082f1164524e65ec85a704520cd40aa88d28f070bcc19a89a48f0305b45ec85a704522dc20f3c005093612644dd400594aa00140f345b98a3e26da002c16d07e62e242d382290b4615fc05f81a1004600120f3c7bf0342)))) (q (q (ReplayFast.packedGroup 6 0x170459f8a7d12890ace02480eb01d2180c0128965176a2ba42f5406380d6001408c803f06a606740318a531241018e0318571164215cc0ce8199004a01ac0028119007e0d4c1fd81770566170c529893708aa2e5c568c46d163e27cc2e0891c93e70aa421180e9049609641d080eb021e2cec01082bb13e6111a529c199074a03a41ce80eb0c060c845cb83388567067407480eb124e180c159898080c700fc0318049185d018e012806b185a018a159cae905650d4e458888313762694616804905d2009407480eb06a624bc301898900c615d659982b286a70124174802502da047e5dc8bb0807f01ac08c803f1376047c24b89d4823f01ac08c803f110630b44dd88b101d603a41558353021e00840118005074a15d41908989140a24bc08f8a43019e3064378411f88aa101c08f846e940b0bbc5028c048aeb001422a8119007e22c407580e905560d4c087802100d6097412584050c06069c497819d08de220c61682bf066a033c380403f85fe0d4c30283530aea03ac07482ab021e00fc0104575800a15d41a948bf84a609642fbcb11044915d617c880d07f610d445f435380d60d4c21382ab074a03a407585f70aea180c1908a528aeb00141a985f708aa01ac1fd83a504ba092c0d38575064211ba2fbc5f700d61efe43f8497111517de37d806b185a0d4c21382ab074a17dc452804715a21efc19086fd00ca15c42ea82cf1172294e17f8a52961b019459b82ce95a317dc03588af05de1efc45445f78bee0aac1a984270f7e0b7c012806b185a0e941908a5315a22b944a682ef12892b960238341059d2b464e182ef1321294e00283fb04ba03a412580eb08aa11bc22581a7023e043401045f780d630b41a98427000a0fec15583a504ba03a41258259074203ac3df83210bee1154237846b034e043401083e3023e2c4c4f9c4b10956144c29645f7804a109c2fb804700ca15cc2b88ae90baa0b3c4c88a8313e60bfc0f34a0595ca2efa3dfc35301d203ac30185748bef253424b89588aeb109c0c08a5286a701ac08c825d01d2092c07588b1110626ec4a880bf02c2125c4ea83531312180c0d3892f030a067461186ea86a7125c4ea804702c202fc01282ef00ca15cc2b88ae90baa2c8c1de85f717b104b619488d480d70464096888306a609740358253065207143df88b111aa01b44ea81b5008602fc01280a10b0a15d40aa47bf82ae05845ca895086a704640968883116201ac00280e901d626941a989d5134a106444180bf004a2624172804916590d4e2028603062e0d4c1808c3286a723cc4978049017e00941b789d8825b0d4c03583a5073a04b42138342825b0d4c12e806b049604b40d3800507f61efc38348e1914a25644a4833311911efe08680e901d60aac17e8021023e112a390c3fb0496112c22783d10a3a147c296846a8dfb009401588a886a703ac125825d025a069c035825301ce032c0588b71038104b600283fb00d609741298353025a1efc1a486fd017e309c45488b906522ff401588ab03820124172841908522cfc22585ef02ae15ec5fc46fd80d600141a9812d0f7e0d241fd825d04a623840e081c50852111c50280cb065218141a586fd182230340ce87048dfb1bf43904a058496094c28f82a291c301ac00287bf06920fec5fe8707084e2c3445fc385088d1c1e1d2839d06851bee0b0817712811bde37b81d703a21bea37bc6f703ba1c1a3f1c9b113e60dec47047bf860e00141fd846f07920f4461046b988322cba339c8bf0ae62c14602899c8cd71724453896912ca248402483f9176117260b6847382ee24821a9c3fb062e11bc1e88472825b01ac4458861000a0974129812d07920d4c43781c108362ff4431806d016e01342d785a382be21ca1a9c06b000a0fec430812d079211b41e88349089603ac074800507f611b41ee83db004205fc01f412d90ee222c1fd825d04a604b42d181c107f6168c43781b304a6096443988970a52223c2e48353087e10944498223042e14043f6435390e6043412583a1111e14b42e483530246219c1b382010fc50d4e1fd80e901d6008433583db03ba077c237868b0c56154c1a984468b93092c12c820b1409168e1258259085205fc2248a05097a082a096c88b07f621b42d1812c8b6b144c3ec45a390da103c214842710de300c43d81b300aa2a245688138825b0fe42da83f90062169c5838c29164501ae00284550b9230242d183fb00d611b460e812d0d72055c339886110da21dc0ce8a89005e1efa339c00508aa0fec23684230ce630a616f8c21888e038e12580e2950b00a401288a08ce700141fd806b069219ca35cc423150919ce002845507f601ac2368c1d021e108c12582590742111c339852d0a2612ac1f1832b069a309c31c467388da092c129852909620a8c1f1867303ba1ae2096c42302fe04b260ec42304960e741298b5f0692111c2a2852d0a1e1502602c16d1511168e00285c91812046445888831312009405f8c190b4624bc54483f90b4e08a45bd8bb1082e01246024b7b85ca30722d1c883080e168c5bd8049008630164d28bd9866a23525bdcc1918122624032857315d22c8c1de8327165e2692096c10d04960964602812d00262a8c10545c9800a046412e824b034e101c2d185c916f62f644584c1d864e26925ecc0eb01d2180c4c48327134a) (ReplayFast.packedGroup 6 0x14cc020888705d20bcc17789a913a2263448980591706236447b80bd004e160c0ab8a47013625d22c1c4010496096410581308a6700bc45a8039021a03a4075860300420aac4c682e1135103061a283a5073a030402b85328ac705f403440c1805e22d401c810d068a0e94074839d01d60084155833b005e22d40758039068a0e940748603063e02e60638b4c805f01d405c88d90ac6221c06080b911b20d1403a8005008e04d402c802e8ac7255402b803e8173221c0498345074a01d41ce80b9007e14ce02d833a817325540b0807501720d141d2832305d20bcc17789a913a226341ff8b9d0016001205cc06d0172010c4aa8913004a105c2b881b1078304242c085d5027204dc04e83c101b6157226dc1b10e15127e17487828823270c167894c87e32b3c14f43bf80b62e5208bc0e7020900be4aa8913135225d44df842105d2184a016c03f005a218c02b886f10d221cc10a8861005e221c0d0824b04ba06ac12c8253044201dc37c80cb07e2221a017c02f007e00b4431805900ae21bc12e8253077e222c0e081b3092e045c43f8897084a16d21dfc03f005a218c02b886f0b4600bc01f802d10c621a402b886f00b221ec43982150f4e0b7c11ec3fb002e006412c83a108461f5a017c02d10c600bc441411790d221bc43d839d04a609641d0889304560dd41b5821b0fd100be24a849d11160cac43f402d807e00b443d805b04a6024c12e81bf10de06c4017886910de094c12c88730442057c10a8786805f00b443d8157007e016c437886100da01dc0208873036221a410a892a805b024c1d2839d05960cec11e81570b5e00b40da888b054e21840368077007e002c12e824b04b200bc0bf88731106045c2068b8d06022e0c0d5820b0265045e20982cb10ee24e457888871836140c58c402f807e21a4430804110da219c017819d020e055c068855d0b3e045c439423d90c20974125823d034e21b40ce841114220ee43bf423d8596024c1d2839d067616bc01681b5111606b45e3823d1106084c217803f10d20b2c430807700320efc43b893915e2221c22a840709162cec299849f09d6136c449423d807e002c00c825d04962dd411e81aa877f218401f800b04ba092c12c8b8d06022e0c0d5888710ce223c0d08b4b10da083c5088780805b00fc03b88610b5e21a42b1814b082201040168869054e01b4020834f069a02842c183bf0b0a157c06888668b0b00bc018886d0bfe21da1dfc2cb0786041c1df886d0bfe181449c8882805b0a9c03680e710ce034401680a10b0616142af85e90786188c31780e105a5104616584108ac70b2c04983a5073a0cec01f8869054e2184036807700820ee443380d1005a1a5c2b145af8596024c02e803e847b1154129825907f62c4c59d84df044901de03b80b70176218203bc0b3007e01dc430889b185a016402b88ab114a227c0b088a70b9616c42d985c50452229c02080e70772041414e889d047a009c1008067117a0b7c1728b83115101de05f8863017e00fc02b886f0212016443d82a710d20104433887301a200b42e585ad00ee157a026c04d0b5d19d624a88b88b870aac19c4119823222a2273c4e704490fd61d2839d074222ac0ce8a7886a723540d88950823f24740d888c682330674492406b84ba094c07580e701620cd40e040638596309201fc06b00c621fc01f89a100920fd461688af02320d4c1d2839d06720cec33a8ba5129a290c2e18157023e024233ac06b007e018c4d0887f02320d4c002825d01d2092c07582df05ca0acc4c28603034d11ce5d2894487eb03a40758a850c061bf2031c005023201ac01f835307f60e94074839d01d6018c430887b08e621b4301832110ee00c41708c2508aa11ac19d88970a52223c1fa8b230bb22c842e0886f0b8705fc5214473807e01ac1d2839d0672092c12e8115034e001408c806b007e0d4c1fd845508462e5c2368b1f13e60c1415ec18108950ace1fd82bc80c7001408c806b007e0d4c1fd825d01d2092c075806305be0ba417789810c06069c15989ad057b11542118c2108d90ace1d2839d08ea0ce2031c06b185a046401f835300c622ac4fc804901d203ac15988a10c061bf445482bb80ca15cc5748bb916450ace024800507f6097412581150052069c03285730ae22ba45908bbf1152125c45c8455172e11b44f985c11149018e08c806b007e0d4c00283a504ba092c01282b3022a05b450281a700c60c844c08b970b862642031c0630566092c12e8115034e0aec33a87cb057a1f4a15dc2a90496097408a81a700d630b40028119007e0d4c1fd80e901d60aec010810f07ba11b4239816d004a25244db80470a522ec41fb89b08577092c12e8115034e0aec15f87cc88e705b40128049023d0ace0358119007e0d4c00283a504ba092c1ce83a10566069c53c84730092009461683fb0b86019449b857108aa2e5c5908ad0856700940358c2d023200fc1a983a501d203ac3018321056626043d5815702fe252402385758aea01923d5c5eb0f4a0e2c3d545eb82ee25a2159c06b004a30b401f8049056617bc2bd806502ae05840bb83a5073a0ce419d8a4312810ace024806b01d603a43018025185a046401f8353056605dc032857315d224840bf85ea92430e940358321007e1bc406783a5073a170459f83bd06722c8c52189448bd7)) (q (ReplayFast.packedGroup 6 0xfc02c805b00ee083c163835317fe0dbc02c82d7064e033c377436f97fe0bcc193894d0362234a163c253007e016412e805b037e01dc37680cf069a1e2a107c02f058e083c0ab802d1106036c0b7886c858f083c0bd8c18841f055c1d2824b073a0fec10780db007e00b416384250df6016c02b836f08aa2c4c53b85130a1e14b423583c186920cea1b7c157041e036c016836f02ee25da1b7c157041e036c016803f0df6016c2f5836f05be18121b7c41902ae083c06d802d13f2009401f804100ee2cb2163c157041e036c01682c708521bea197c25d04a6015c0e2814e858f055c1fd820f01b600fc0058131003200b4086825d04a609641d082250bc21bec02b814f038a11541f184b30955036e01c80da841f1724508886c82ab15a42574151981a21b206dc407034a04ba06cc31b169902d607480eb07b60f74010402f805e26fc05a80d9060e274206cc887016a00bc4df80d905f626a206cc17b0826012406c898d005602d416f8b7d00920364107898c81b300bc4df80d9116a033427c40d9805e26fc05a8887060627440bd802f137e02d4443802505ea26a4024830313a2104c16f8b80816b00bc4df8151001605544c680db065e255405a88d900b226a4443891305d627445e58b83116a23dc4f382c7004a0344499815d07ee080c06c40b5816a244a163cbcb04ba092c12c81ab0416182a05ac155131a0544005802f137e02d44438029004a24cc45a840d0be902d60aa898d005e26fc05a80b309f201da05ac0b502ae0cbc4aa8155131a0544020800b005e26fc443836f116a01b40d883c1058d0dbe5e585f5081a061205ac88702aa263401789bf06de02cc05a84f911690dbe049832f12aa05544c68151001600bc4df825d0496094c0df816103621bb406681ab16962fec3ba432f81b605544c68151008200bc4df805700b623644d4888705d627445e583ff08522e0c45a88f713ce009405a844b02fe0dbc49940db82aa26340a8800b005e26fc12e824b01ce0cbc443853300ae016c46c89a91226036c05980cd035622d4012841700da15cc2b88b210b0a05041e1875f0eb2073407f87668b0b1dec5a58bfa87870a9c02085850abe0f0c597458581ba2d9a06dc1510a66016c4d482a71226015c46c8887065e05544c68041005e26fc07384f9116a009405a841700da1b8c31b86ef0ae605142af80db0e2d14ce4438155131a054401789bf0b0a2364065805909f2244c45a80250a651616489809312aa221c1978151008200bc4df805d0b0a02cc06688b50362009420b806d078215c22c2c887065e05544c68151008200bc4df84f9116a2ebc19389e2865f221c0bd89d102aa26340a8800b005e26fc5e5815704ba092c0d5816d16ea24ca0aac887127a054419788870056015c46c80bb02aa0104032857315d229f40a8832f00b626a402b88d902aa2f74443432f82aa0544443802b065e244c299c955110e26a40b08041173625d2197c955110e0584015815502a2010401789bf04ba094c02c88d9037e244c0d880bb00ca1c242b880cd078201b445a4155910e0b9401589a902a2244c00c800b0b46255402c88d9008225d409bc161036208540aa8b37026d0546002802f137e03340a889d1005e26fc19789a9064e2b3227cc03b06322d32197c15113a200bc4df84f906322634171802f137e13e418c898d02a2274444383eb082600ac1978b2289f3097412580eb0116003401c81a8865f01242ec820f96422f020a8c887005e26fc0028bcb131a039c015832f02a225540238161041e26a417284210b821d5459785ef016616ac09c81ad013213e446c420f92aa058401789bf04ba03a4125825304b203ac1558329064e109c46c89e3039206dc32c802100722d6449988f713ce083c101878482a30cbc01789bf04ba094c214815115fe0cbc087802f137e00145e5898d13520b94066893d04ba03a412580eb0dde198401080390352077c3bd432f805e26fc0028bcb131a00ac0ab88f7065e24cc1fc8975170e167c2d38b210452055446c8329065626a44f1804917850cbe0ab802f137e2f2c4c6802b01d203ac086803902fe00844aa82ab008e26a41728b3881370cbc5df402f8a6623644438043017a026c499802902da16bc03285730ae225d45828b21178a279c01789a9165e0dec5b3841d13c60da44f58af513dd00be04d8933110e00a40b6853311b202f402185af00ca15c42ea802f116a09742c2803b0552094c2d18955037e060453681b10f120be44e845af8a66236402180bd013624cc014802f116a161401d82df05e627441ff84f511ee0d941b789e68b4703a4075810f00b600822c2c09b126626341fc85850166221c17785a311ee28fc4ba45a3813605b44994585868a026c01788b504ba092c060c1a90181160e1fc8037166a2c72299c09b005e22d41a2825d049606a406380c1874a03ac006808900760c7a04dc02f116a0d141d280e901d6043401c80c112aa026c29986030042263418f82ab169a26a4059888700562e92299c8870182255429989a9013603140b08b8e8a67010404d80c112aa016444388d9122602f4299898d005606c40b080650ae2175409b821512e914ce02c809b018214cc24e89d08a67244c46c895504ba094c12c82f9037e25d411081b1042a1f9a04dc0c112aa00bc45a803905be) (q (ReplayFast.packedGroup 6 0xb24497818901b506e603c81a312a2011c02e81b9131200ac107802f06de002c02c82c711aa01942b9857115d2175453e8a7e86df0aac03c805d01d203ac1b7892f07df043401c802086df017403c820f0372262409683f906de23ca0d1c07900ba068c1f7812d818a02ec09689ba87df01e402e81b91312068c15585a3007224bc1fc83ef11e5068e0dc89890056083c01789a50092068c4978039058e0aea0d1c04903722624015820f005e0fe447983f70166031405d89bb11aa0c6c195800d13aa066420c81a316390fde1fc83ef841e0dbe51f8970859306e44c483f90056083c017877d058f02cc06280d9137506e6107802f01d203ac154840500760c74164808f169a06640d280b3125e00a40dc8951021e168c01089a50082015c03288d5121e15cc2b88b0516422c741bd85cf07ee27544ee895d0a1d06e601480b3008e01942b98b05163a0fdc1b289d880f3017401780eb0372127403c8023005600a401382a711d6023c20b82c680f312740dc805d07de0dbc03c82ab0596168c01d8c0f13090dbe02e81b907de0aac1b785a30076164224fc3291199105e2028b5487df127c24e81b907de01e6193894d008e083c193833511a602ec03c43ef893e0dbe24e81b9041e105c5ff83ef00860dbc05d806486df15c42ea8b4706dd127e24e81b9093e14cc05d83ee8a670cd419384f98176234a274c0bb1185127e10781b90556168c02e8039093a00bc034857315d22c1427c8a83093e11541938091138e16f42018baa893f0aac2d1803904ba094c20b81c503160efa20bc09307df12541d2839d0742304c58541b980ba06e41f78023005600a4013849d005e03ac153808f034a23921f7c20f005e03ac24f849d07de02cc04580d9011213e40cc81a50bc6105c04843ef893a127c1f784e889f30adc15344e9841e00bc07589a106360364064808f119e06640d28043124e01942d085bc895f010c25780c7119d127e0178455041e002c27c849f010613a457482b7093a0a9a27cc0390016083c1d2839d0742066404084e9160a16f453c83ef01760314463832b012113a625785730bce019405d80c50706233c19589a0895f03ac0738049008e010c4a488cf037602c224fc0390076083c00680b3093e15cc034449f841e00bc582849f11d624941f6811b08de080c2018994893f2ba401783ef150626c4201846e882f15ac2de41b980ba06e4059820f005e03146158049082612544e1831b01b200340118039033224dc1fac1a30b7906e602e81b918560fbe1078c00858f069404842a786360c744c241b9805e008c0158029092a06e208cc3a5073a0e840758a79023226020dcc0eb132224dc08cc31d01430694047409d80462cba03cc1b900c9017601f805d00ae01e41b7820f007e017402b8079005e0b1c04e80a10232009433a4119807e010403b820f00ca15c42ea8b47036600fc020841500ee24543098976814300fc0208077116225444ea80251619027601f800b09f2027425789a4813b0bac08c407980ba0cac01f805d00ae0b1c03b8079013a26944588951013f00945d2409d858e017403c8077041e0fbc10782c700ba01e403b809d08262cbc01289cc813b083c163805d00f20274017803f00ae25244858b61136610ac0c289b6813b00fc02b8041035a02744d28949013e2d1a04ec03f008201dc04e88b112a200942108ba0813b00fc0208077093a027204fc07707dd0276457894d004a301c5a34079893e26ec17589a080bb0b1c01f8041003201dc107802f013a101c02e89a5119e22ac03680250232105c2b985710aca17542c08a6d1292242c04f80a1035a06d44d68455085e2cec03c814508aa01041d2839d07422de419d8353054e11ac1ba834d06921cb21a9c455002e00641258333825e06142b0412f873a094c12c83a1095614a42a04079805e101c01f800b00ee04bc0cc807882330bcc4d082df05e20d4c4c0405d807e010403b820f00ba0bac2098bd708260bac5b68563114d0176487802f11aa22c401f800b095e0ccc4ea845500ee0104107802500ca15c42c08b2100da027420382c7002e006412585cf00ba27742178b3b023206b40c28561054f11541d2839d091611ac19d834909d613a41a6872d013d061622a8b48823300bc00584af0082083c01280650ae216042ed409d858e00fc0208077041e00bc12e825301ce2cf454284f900ca15cc2b88b05164206141538119035a06fc0a581c50282027449788b111aa243c0838bb1033a01b42af83bd0ea60374168409d854e01dc01f8041041e2a1403285710b022c8459e841305a20fd446388a111fe01b404e80dd01c2196c2ae43f580ee00fc020820f082600bc565849d17a230c44574185934a0fd42de89268233046403b820f150a00bc16384f9180200fc0c2814900ee01041078a85005e0b1c27c80650ae22c842b98b05002e24bc45888d5121e2a245d883330b9e26241fb89d513ba143e2f889d889f32cf401f800b09f20bac257c4af05d226ea27cc9a505e60bc44d08981181230aa257c2eb05ca2e344c44119858e046438343c3918e0dec49b4119858e2c5c0178b3d181201dc10783c30dda1dd41fa811905ca0d3c3c443c3967a01dc1e181d703a203fc3bc43c383a21baa163c03f00b60624163436f92a212544ac42f585ea0d4e18b85fe858f) (ReplayFast.packedGroup 6 0x231215dc4db119506161298259042a088438c414f808200644d088af0b460164012894d121a234c09b896c81432c7c01f8017003201dc02f802f00ba0fec12e8253029e028421385a300b206fc067870917fe115424583e306062e2a050c03f00c6017401783330141053e58f803f008201dc031805f00ba083c01782f91156009403285710baa0284211835300ae252448589b7030a2e8c4d940a1892e26b2031c063004a009c44e802f00ba017c031809b005200ac16583a5073a0284492831d058e2d32050c02f00ba017c031802b041e03ac0d282a7011e022418e894514d2031c466409b805200ac07580790dfa249418d80a080c7012402f805d041e00bc075814f0136018c03c831b01b2032404780b303320694032857116420f0c2c188cd06f62642031c09b00c50a9e0bf80da8137053c165802f00ba0fec107839d08aa0ef4235846d06360c740cc81a5010a0aec23883f7082e03144a6809b054d105e024858308e50fde07580e70376015c05843df818a13e215dc0490122249406282ba877b017c0a7802f077a0b2c1d2839d019a0b1a1dec0eb011611a4044434f80322d0a0f3c42308aa0f7c1f08a95025e0ccc162834f01b1053e165805f005e01741fd803f0032005c0f3814f08aa108c1f1835300ae0ef40978b5f058904be22a824b025e14e42b043bd805e017402f82cb03ce053c1a983fb08aa11ac1958305163d0d4e01f801707f6108c00c845507c60e9412e839d04a60ef40df848b06760d241a9846a877b00fc00b83fb0846006422a83e304b20e841de8b1307ee12ac25984b113da2cf423643f7802e0fec211801908aa0f8c12584dd0a260b142b0834908d50f060368a62877b0e941ce817f167a0f045cb414f8092083c03b80650aee17142b88b210baa017c017805d07f6097412983f7038a105c2148b2f077a106445c8bb1078605fc4f6814f03f211344bb41e7807e0b2c02e802f0666018c017805d059600fc1998049041e01dc03285710baa017c03c83f7082e10a402480650ae22c8430283c30ae62c14165866b178a079c3f14417859623845ff8bb287ef01dc01f8057174a2cbc20c89588667005c00c83fb04ba094c22a842307c6112c223830309160b141958141037d0c0e1ce825304b20e8426e8541179e12aa162c3a5073a0b1424542c7818e0cea0c2c3a5073a0614162c0ad0675038e1d2839d07720d5c06680cb007e08f41a1407986060b12034c1a50301017e005803f007200ec011805d041e00bc02f807900d2038c163833300920fdc20b849f00ce0f242b88b210785127e4c888cd01762e4220bc02311f213a435c43f792ee232c20c8bde8793068c5ad85a6866726044778927119e25a41fc80bb147d0b1e017805d00be01a4005803f074a0e7419c831b01920c1c16340e38852002c01f803b05be06e43ec831b01c60f2404082c787720d5a034c05d00f210a402f800b007e00bc1d2839d00d206ec19d830714a901e6163805f001600fc01c803b004600bc02e820f128a24744a4804905ca01e4199894d018a0dbe032857315d22efa03cc00b007e00ec4a2894905ca008c4ac807908322f7c4644333801600fc22a842316be122403442c7808e04d402f800b007e008c017805d041e0b1c1208333084601a40d6836f06fe26cc4d0841f018a2e821bfc42114a10dbe017820f00be017409a82c70666002c01f80390a2e06045894333826a008c00580790666233c5a088dc8667011c05d80650ae2175459082cf0b8226b2164c42314a90906005803f00720c6c1838240858f002c01f803900760b7c0dc831b0483060439041b983720b9417789a083732604174898480f3097412981c1007e03ac0738c25019202c202fc00b007e017401783a5073a109c02f813500f20bfc52a833f0273031c035409d859e04e420f89f480d3004400983fb049611541f1848b066611ac043846c80bf0174005825d04a601a402f8aff117e180202fc06900be0174005803f0072027401741a387f22e1a04ec42700160e94125839d04b22c4417f8a55067e081c45f86010152027406288f10122272c486896d01a307f410c8802813b1cbc1c4872a80d3017c02e800b007e00e401d8023041e00bc4a2891d07f201e44a680c5183e01a203cc427001600fc01c82fd01a1017e02e8427001600fc01c802f05be01e402f809d01a3060453b409d80ba002c16f8619084e00fc01c8023005e0fec107825d04a6096404e8aff088e139c300409d85de23c404883f9121a25b452385a1170d017e17782df0c3200bc10780b3013a017c478409d884e0fec18d844706fe0d5a02fc05f05de0b7c30c836901222c441fc89cb121a03444b68b870432167c12080e480f3002c01f803b00f2031405d849f130901e6005803f007623ac02e82df0046083c30c8369162226644838045148e03442b8824101ca08644b2405d805e017403c82df059a027417887c515fa164204ec07900ba00bc16f82cd041e262417789bb013a04b606680d8813b0bbc4dd82e5134a00ac16f825d04a6002c0968b7b11e6275419488d5038a010c0308ae50ae22544120880d0c020da41098b9f121d01e6107825d04a603ac0738079034625440dc89a5058e002c04e80b3018a02ec4dd88d506560704058409d88420272163c07903462544023805d005e))))) (q (q (q (ReplayFast.packedGroup 6 0x7040e280711585026e185834b064502062348aea80f313845d6406d80520fb430a406b86162dca034c0e901d60fba031c40316dd01762948043876e155a019c4bb0a5900be18b846a805b0fe40194023810a11aa006c00d0086008c17d82ff10fe12744414023808600b401780eb00ba220c011886d0072069404782b306361efa011c04300c600b40638022806f08943004023808600bc006806300ba220c011802d074a0e74431803705660cfa01bc869009600bc1668877006e0fe4155820f0332020458e85a30b3e21bc2ea8a7f059e107c4458893047a2c42031c06b008600b401782cd001a018c44180690f89018e01682ab07f6109c03685a300c60af2036c02d001600e430c8b11112621b443388690496096443988bf040e08640fe8381100901ae021802d001a00bc125825900ba220c434806d00b2031c588806b11260a9c43988bf10da219c10380d080db00b403483a5073a01b4164833e80db218c016806905560e9412e80e9073a094c07585a310de06fc0d8868f004208f419f405d808600bc0168069182d0036021802f001a00b402e806986360ee4066835680bb010c60b805d0086220a031c0eb034a022202fc05506fd00ce01b8b64801b0b7c02e8043041e00bc016887b001a0c24019803b063a21bc5a68a6900bd0036021802d05be0c0443b800d0086008e066802c801b00bc18d820f01b20034011803903322da4436405f818e218a019c88310f6104c08782df041e00bc07480eb06120aa401d831d0042023c0208199034a219c436803307e90176021805f060a0c1c107806300ba2c5c211802f08aa010c1828877005a0b7c10780eb00da01a40d28039018e0222036c02d07f614742248181034a3052031c06300bd01a6439886d006e223c5e285a7160e2a0a031c043060a21dc017802d054e21b416f820f10e6018c2f1856b0346219a031c037177d017e01783fb0086017c21485b880bf00bc1fd806900be002c0208043041e00bc075802d111621bc16682cf10ee01742d6831b160a023c0cc81a510da00dc1fc8b1c80bf083c021802f007e0b3402f824100b9017e017803f059a0fec021820f016a2c94610846b0636017643d887f111621dc43782e11681010e017805f0086018c02e806d08520b7c1fd820f0496094c302844b088e308428f82a30136010402b8141013a01dc5428b3d0dee033c03c81510ce6018204ec2df059a06e418d80e281370b7c01f80b508d60b3418d81b880db00bc02e804300c60b7c1fd806d00d3108c19982b3089601a401f406d80c630940218063005e017402f8079014201b4107809b013a0b945728948814302cc06c8076813b2b944a2406d935a0b941748991171a270a031c05f00ba00bc1d2825d073a094c15585a300c600fc02c81bf029e0cfc155805f0b4600bc02e842700860b7c1fd844700da147c4b0406d841e017402182ab00be168c031803f00b200bc129825d037e053c04d83fb084e0b7c2238bff007e010403b851706820272031c2ab00be168c03180590271018e02182df005e0aac02f85a300ba109c1fd825d073a094c0df806308aa053c24584470a3e2c442a04063874a0e7419f802f00be04b2021c05f005e0174107825d01d2094c075806d0136010c15585a305fa0ca40df832717fe1a3c0108041025a094c12e81bf17fe1a34348825900ee01942b985710baa160403182cf114a232448083c104421f9a031c3a5073a0e8445c895916162ab448a4043805e017402f806d013601e4031820f1302010c01f8077008201942b885d50142015c4a482cf065626b2050c39d00c60e941d0802f00ba017c03680791302010c455809b00ee083c01f804100ca15cc5828c0514f215dc2e285710baa0fec07389ad059e2524214817f13da0cbc22481f9042613f411f89688087083c01780eb06360364064808f0166233c0d280430142249a036c3a5073a047c19c811f00c600bc02e806d01720a9c4938429021e017c1fd820f08aa04644c082a9063a0f8c0f3846a8233268406280a1008212ba05cc063023e2684062806d00be00bc1078949008e02e408a82bb023102e608f80631292011c4d080c500da017c017820f124e02844c0831d01722c5a08fc06d00be0aac2d1818502720aac02f85a3023e011c02188c8823f094c155805f0b4609740df83df01d603a40c28021021a2a54036805d005e171c1078137023e23344a28925036200a4347865900ca0b542228571133a175423d8a7f083e266208fc10d00ba00bc2e382ab00be168c107802b00ca15cc2b88ae90baa04bc5df8b23023e2bba0c2c06d00ba00bc2e382ab00be168c107825d04a6010402c83df037e053c0c282bb805615d20c2c907128a26444b2841b0c25053e00b842705560fec22a848b07c60b5c1818446826f0f7c09b8497130a10440158c06826f24dc0508990825f24744a280a180520dba036c06d041e017c031803f00ee053c0508041002e0064017805d07f622ac01280650ae2175458b805712920b3c4d68455084611ac1f1812f0589039e01f8353066501b6107805f00c600fc03b814f0142010400c802f00ba0fec12e82530b4601645ce81bf019e1bf4032857300da229444f889b026e229a036c25904a608840738185128a240446482a500da18ec3728a4d0e31061615d818509b6) (ReplayFast.packedGroup 6 0x11a456d8add034602b60568337066209bc06bc06909490356147827105f20e34428400986ba00243da8757050e1e32004c009074902de36e86df0ee6216405b882707be07a40948ab8816f0a34112409784ca0fe2004c2fd0256106413c835d03b2105c3fb87610ffa0a2c03187e504da1a7434d86970d3209e4290846915b6060c2c987f9096a0c4430f859d01e603c404a8097016e03b406b80d500122d5c072837d06810396109828d01ca0da4112c359044e08940a28257061d0d6653784f1028f051c0c4430f861e06aa188c30b05161a7434c85210622038c5c98475099e134c3fd87eb075a0d64035828d0c22096411181470a9d060e14587fd0c2e038c5c984d30ff61fac146818304ae09640f981a900d6048426642fd8832076417e812b04f2154c04087f688330d741d287ff050e1dc220bc7f70ab20202208c22d10490d7607d807085fb07943fa42f98aa60a8a095c2f906ba04ac03982fc825704ac17e43f985020fde11b829e87eb174430b8b928257077c3f080630f8209b43bf835d05f209cc147812b0f8603ec107875b0aa61f740c6c4d3031904ae3f0837302550fbe2cb861701e60c44049847503910636142822f03d2038c55f8bed0c3a024c0c685bf179206fa1efc827045e21721aec1df06b90f6623184b90a550f0e575852d08ba118c59843c1884e0f8a1b9c295027e0dcc2ce861f01c60c44267847517e10dce0798093067e02821aec1d90f750cfe12b80d083e307c406841f786ba0d6c0fb414f850a135c307814e867b07c4131430f810e01fc01081f1176d0bee2cb86170306095c15e427d84fa0a7a15ec28b061d0a9e01e8b52843f038410f859b01e1093e1fe84ca841f0a3c1514039835606a401c8b84838b006c008808a832b29240ca816f02da287a0cac16b149104a6094885d09aa2162094c4d309ae2152092c1290ba1048e23f82a680c7018c1b9409d84ee082a031c09d05f6018c039c54915ed018e04e824f0666018c10780b300c6027417d8277049e0a3c07d82a3024614a41088125032a148422d800d15be0af412b81ed038a01ca15ec09d05f609dc127828f0546048c294820a838b194c358832f0679065622d800d051e07140ca833f16a20af45ed81be841f077c3f0412385f6027403180b30786048c08982570616083c1548325067f00740098088841f09dc29884c5096e09bc0e08143067d048e17d82770a6213141e08521013a018c059812307b20c2c10784f506490f660ca808901d6098a1e1c06303be1f521e0c277098e14c2079c28b01e50cf636a83ad15ad083620083fd041908fe1ec83d109ed02ae11f853680e702ac0df807306790ef6203846c86470b241f1426f8902121c1f141c586460a3c1378b51032a07121d0c25703890dce03182fd83ca0bf2199c1eb01a10af629282bc864700e410642fb80c60be60ef87de832b095c0ca81230111093e03181e303be1dfa0e9c6cb0d9a00820c1c617064502760ec809c825703ec3ad41298c2e038a04ec06303be1eea038c1e50565018e094811d041a02cc038810503ca018c35e86bf0252047404e845f154607643fa814305322b842118182813b04a408e8275040e0274094c07103ca0e82038c06300e209d409482a3023a0ccc08e8275013a081a094c11d04ea093a038c06304ea074c14782a30a92148417d819301f604a40f186650cc61ed43ab81ef0156071421784811546082c1068259025601c2094c27502522b9c17c41d381f6018c13a81d30526152415142418762150c2a0847d0481074e1b9876103a61d5a1b9c1e306e61e321d2c1d910010e860f187a280e301c459d439d85c628b20f7c28b03dd0dee43a817911090dce14387b486870e8c1a1435792fe27840be889886a7109427943418fd61fec4008761065f0a2c0a780e1065d0a1e143835683df064c0df8ae1012611d41a980f280c7018c0f187b280c70dec0318557023a0dca038c52503dd018e1bd811d03ca210436d86d904ea148c1498af30302062c214837f03260bec0d48ad908b60fec0068447068207bc038846105f20e2c031437f83b21ffa1bdc11d03ca210413a82a3049f093c103437383161464106436f891201c21abc47901320d4e2f9831086830a6c1a0422b899e08aa1a0c48508fe07ba092c12504190b6e243802101560b6a19fc53115460b260cb82c88247048c10343338a52083211fc23f0c410cbe2f980f086472854071430f86222c0407942d589120b52181c12b097e083217fc0b302090bf60ef87c8815702b405542fb81d207b456942f98252083216bc3b10a8105560aa813685ab0a6c57d42c9861e1162163c1ed004107be13a8ad315be07bc1f1424189de0902162c03916a10af60f782628133026407942bb87960f1c27b42b9855a170a159c1d90fe90a9e24283e2848313ac1f1423f8ade0a7a11ec3490571083e1a4858a83cf137c27283e283730eb419f41a3832606a202ec51b00b906461718b14830b0a245f0415180922f02085c10b0321053e1428a98827301545d94137806a2a0a097c16314d902e61d980b8825b00f45a5411f80b6203208cc03d0c15039e14d848502862b82071c28b0a69036613b84c70415034609f8a9681930eac14b854081730a6405780f6816b10c41b982dc81430a54504409d84ae092408e81a880e3)) (q (ReplayFast.packedGroup 6 0x149420682a9167612544bc4027804e01240ab84110ae62ba415a402785d6104c0248157167e17bc2bd8067004e23b2225c5250a4610cc278441b8a4e148424e8499110200bc44442b587d60bc415a43df864e0f22026c32707bd00f608c803d04be093422c4003808e112c4d383270652275c46b841b059e02ec2d9804d0452000a225cb4114d2112c4eb445995922e340d54451875a10b44eb84511166069424889d288a30eb421689d704be093403a81ab05ea113624b89bc88970cac46b44498a2a2782222c41713710f06293852505560f021ccc2eb00920e6221fc40d0a4a14841b284c90a362802217c32307c9109619488d6883f270419488da88230bc45b143e986e213ea169c2eb05e2260a028c25b04aa08840ab839b073e06242028411081e10fc211842706ea014420c8a0080a3014412a825b04420fa4169825f04aa0704291894b135e085c21242d384be09540e0852305a6240c4ad821906d6107c23c882085a7148c5a282170b6616dc1698917084b06cc20fc7ed0fd213443f743e984be09540e0825b0442250c482896b12f2086c1b583e8882f267c17288988823043412d82550442062420084050a4e14941cd839f075a0f8c1558375082e147428f84450822109421789b9083e0b944848967132e0dac2c3441f90ea21ac10b836b0d5d105e1cd839f05560dd412d82550442105c2088425083e10be44a89b505ca266a20fc523083e085c10d8904884b21c44a582e5128d105e155825b04aa08840ab82df082e10644b1839b073e0aac1ba85231402085c20fc6b70d5e134435944198a42148c1dd8556882f250c482896b0bda25f2208c39b073e0aac1ba825b04aa088429186ad0d8a1b2426b897d12be085448c44058a4a148c212851709e50fde24c898e87d306cc3f443d392fe140c50041378a4e149408683ad07c6262c205813713b50eb62938525021a0aa420683e28103149c12f82550a46020424a8979093a10b42458aff12dd0206155852707461494130839b021a0eb404083e3081e10b41e983df892a264a1e9c3eb092a10f428189f6879312544f243ad880e102c1d684150932255a1d6c49915aa27a21d2c9a713160b94442437f87d60fa44cb435f84e60d7a169c05306d60b4a0aac20102a909f613b855082db08cc13e414f833e05b40a7437b84b2094c110436f808e0584032415d848e092408f822082b705745098a2102b6285a0aec15d02e20594535415d94e20574543435f8aaa14b2188c4bd062102b62a980ac86bb0a6c29f430d88ba0c321acc463098614c2145c28b1725063e13283f682eb063c2e6818480db05d403642c989020b221a0c25d001a116c12581aa850b0a145f64339887e299a19bc395070a0b72198c39b06750c8e1b2820a863310d41f1431794320b8c50d4315878e0b72188c2770a610bf608682fc861f0e6c1d1833882ef0dec0bb817b12e50bf608881a885f701240c842f988b60032069c35f01a50b561fe840104110b1e12b8206857b09a433b426f821a09ba0f6c0830041034e0f680d284df043c0c04245880a0b02112c2dd07a60d8210fc70b039a1bfa107cadf058e098a102c6170b2e064c14a82bc828f10fc0a341af8a9e14b2019c0ff00662bdc004870f052602dc0e88704806703fc10280090ea21c5407d874f04e60a8c147870f0dd21c74142826d00661d342698bed035e2afa019c0330e8508160048b1b04e603fc3a741f7827e07d605481be83e707a4034418d8296089a0c1c02b0791053e03385a11639028609f85e5014105062088812825708d411c883e822b0a0c10f40e78982082a06bc0e1029d00260f1800881330a2404c40d5852a0bea056c273006502062188b2680d3063c1358244807309e40404009807202cc082812b00120b54034407784f2098a034c1e500d101ce203846a80d30acc01cc00901aa01cc09580d500121ecc031881301ae0a4c05b827100722134073845100d2216c117882480d3064c291806310b62144056807715ba098c03481f707160d9c4238447062e10e41a38a92815b1b6c36c8193010e02b4074836e815b148c131806903ee0e2c1b380ad108e111c18c831d0a760d1c24640d78912035a06ac009052604ac1bf8549016f09c415140ad874e0c541b34069894e132a01cc2930a9a0a8a004c039001207944214009801204ac01c87b501f6213c147827110be1dcc034882705f2018c40a83df050607a4136846915b6068c2568115040a214c2dd84b50afa0df405b406990be09c436e86df109e035c0c980a108d22b6c22881a3015a06aa01cc12b0012064c031806901aa1eb413c846900722b6a06ac7b300d301a406a82fe825307cc11140e5827e0a540f740d7827e0a5457040ab850202aa061c0d70186031450140d7948a02fc51c40d581720022034c009025603ec06a8271041e0a3c03180e50aae01a435486a70ec6204440281ef09a60cbc0a08abf101e024c1d685d7101611442348adb061609bc56e80d7034501a613680690eda212c0c6881e80d309b4290819308a211a456d8add034612b4043807f022a04a40f78141028601a436b818d0d6101a608680690042098c0fa826f064504a613687650ede0a140f4822f09a608142dd86170a69039606a83730eda09c41078373051e04fc57081930142155c329865108a2) (q (ReplayFast.packedGroup 6 0x1560b1804e80a70b2c000830e80a30e8c198404f800202ec01285210f5d013603989c08087132428d89ce806b2cec187402f893226f2015c5270a4201ca000c02b0002001c0178035113225fc2098ad50bf22c84021899e806b00bc0268356805f00ac02783b7006a13f428a899b005e0bec44a40358a42148c2ab402f92fa05f444a402b809e01344ef8449009e01344ef898b0a4a148c01a83c709e20da4488888500a6001c0158177005d00d6027804d13be00044b984ad004a149c292824d04b60e7c086820b06ce23d4098820100261e441f18885086605944a940018002013406589da8003148c00083eb07ce0142000c0350bf617e42fe8ae9164208a400089971122010e209815080032c840038109000223b443c804905ed00060038b2300020e0a01ac413000e0154084843d09fa010c4cf88fd006a2c8c2f1857b1132012420841098826013c003810912fa259c4748511006a2c8c2ec8b21026e112c482836900a60b4209bc94302d221d2084c17d02ce21c420585250a42225428884c906fa112a02ac00712f605e421e84fd008627fa027c109027a010c27e8067026e10740268007004a0dfc02a804f132621e44b38a4302fa10f42fc8b2102a9013e012817f1486013a0bfc88d12f201240be819080ab04f4033837f008613f409b804d000e05fc0d5897900aa256a0d5c32b009f013c0bb819082ff251c4b3805580aa16220aac0070706013e024804f10c904f609b804d13c227ec4cf813d093227c209ec3eb000e0094293852101b60ef4460819900622c8c2ee857f05620cac4714137892a0426267804d000e2784021806709fa05544b940cb93c2019e28d80438a42148c021404d860e013202ec165174d013602e804d004a100453d800704be095429186050382019c06581e30e11032e291847903c61cd2033c7a908f21e22026c05d004a100453d804d000e009412f82550c0a07044ad81610dde07643c4405d81960e6c1658025080229ec1a1404d804a0134183844e809b147c44c400785be013402e85ff000e04240338416825b149c290846a8213042417482e5130d042644082e110f1001e16f805d0bfe001c026887d13060bbc4d180e79372019e1db806680bb013400382df00ba0f9405d83b9088a019e290852300cd02ee01283a30642036c18f40678a3e155a02ec04d05be0094227804d004a0e7c02e82a714e90176126825b01cd0136026800705be0094126825b00ba0e92026c00705be009401382a707ca009c126825b0645009e169887d05c621e2003c027000e00f4026898b00cb00f401284510259013600382df05e60094126825b009a017621782a6809b01344c3405186fe263c02e899e8097085c3cd4027800e21e41d6842d111a0b7c01e888509262204012812d081a097c12682f517aa06aa003c10d0a4a149c155800707c610b401382f1092a2232003c02705da0bc416f88810816101c1f582a504aa096c19480070082016c4358871111222444328415064e223422981b700962254110803680970424250821b078a16ac09e4007878e0b741b483270652102c20383eb054a22244488865111a0dc44358895009613fc2508007043221d2013c03d004e221201ec10d08020f02013c2df12e6009412a825b1222009c4a98221042a059429080250f3900de292852308620fa2013c92d1816047a012c25f04aa096c028817f007a0b7c0128435023e0eb401b8065110a0bbc01389bc80cb0b7c08f825f04aa096c17882ed004e220201bc2df023e097c12a825b10f2262c1798987004f2bfc1b88036804b00f4012805102fe21f44d382f305e2268c0138982807b00f4033802500ca268c028817f134e149c2928521093212544d589af080e11ac5ed834d069218e201ec067004a01944d1805102fe269c01e85270a4202fc45684991356101c18d846a80cb019c01e805102fe043418c840700ca04dc05d8499083d04de4de80bb0849019608680510632101c033817f07ee0f7c0ab805102fe00f41cc8435055600ac488804500ca15cc574813711e90fde4de849913810f7e24c83de87330e64012805102fe04344c1898b0632101c1fb4399804a01440bf85270a4a0434154840d16760c644d78495134d05564ed898b13be23d425081548633149c29282ab0631019e24d849d004a01440bf8525134e274c24b82ab080e2f6c4eb403d804a01440bf85270a4a0434442887d055610d41f1840709322222012c03d00a205fc0128885082621d40ab852300ce22041cc85b70bfa126456a88891122017444c4399804a21ac01e805102fe009444280530705019e028817f004a12744424027849a096c1808026807b01440bf8025110a0b2c126825b05be0b8c59588791102009e01e83e4804b0b2c028817f049a096c013802505be0ba41d283e5137a00f61b2820b00790096028817f004e0124293852507320aa42068b3b13ae10fc2f7857b00ce00944598ac9089910fe1cc83ad081e2eea1ccc05102fe009c024898b0056019c2b883991642012459f841d0892277a033c15700cd0e66024857116420e645bf89de87330124225836916cd00be2ef8066804f01440ab85270a4a104c1758027055210341d68b3b086611641cc8ad5005e140c21f89fc805f149c2908b77093a12544e2802f13c9116602880270a4e) (ReplayFast.packedGroup 6 0xa40b88213000627fc204899f05e2100c4f8891b008a00aa02cc0251372010412a825b0bed00960028057021e25fc000893f0a4e097c292824d04b600944f0842907c60ff41ff83fb05aa27fc20b89f1035207fc0cf87bc804b25fc000893f113205c401482eb07da246c0128573160a02dc08d405784aa096c110404184aa096c0208221008225fc000893f113205c401485270a4a0e6c12a8057028a016c0a6814b11c603dc4dc834f00b2278417584130f1216343aa405992fe000449f889902e2093412d83fd07fe0b544ff841703fe1e3a020c97f000224fc44c81710a4e14941cd839f0082016c4dc891b00b228041ba821906d61e6440d8149082e0bac1a783ff13c1016602d89b91132000449f85250a4610cc279851709fa01b44f040418082280402c8037806e26e202cc96312fe000449f889902e2108402c85b300c101664b18421008228044bf8001127e22640b88029160e01644ff8bc50b3e1754030c13b123501662888b83017e267c15a89e0808325fc000893f113205c4014896300822d142d68b05178a27fc2d98229042e246c0128061012a26e416c8058812b2e0c20b40599236258c0208001127e00a4083825f0736095402c88e301ee02f44e7832713f607240db86870eba1fa406e80950acd03460008525049a148412d80d081cf000449f85250a4207e40ff89ff0a3a093a068c207049d02fe292852306a502ee1038b4e816f000449f81fd11f902be12a825b099e088c3cb407d800a01f40f6409d800a101c5ed408f84860a7a032c26902d900be14b8542800b0014017404d851205d2018c25f01cd0076173804c800b00141dc8064803329940b08a0e8027031c01f4005800a027405b80af00260ab4154801d005e006405f8089011e0d5418f40198062092c5754005813a02dc057853b0a460064009801d15ae02ec04780048177006400982ad05520074192831f0176022204ec09d015d02fe1ed83cd08da0ab415483250d9d02de01780b7015e0eac1558019055a0d4405f833a816f02bc24480b701a218d40eb862a81a307940ec868a816f02bc06886470a920a4c05b40d1815e12240ec86a30d26152401c40bf818e00fc01840af817e0f541ed848b01a202bc1e682ab055a00bc1d48bf50676116c0de81bb001a2b5c290846d0caa07bc37040bf87aa0f6c24580d105560ab401783a9067602a408483910d8618f41a380be82130f541e6810905be0e4c223410982120e3c3614109879a0f541c8844681cf00040d440db84ee2faa068c3b9005d009e01383a4819b000412f824d035102be15582ad076602bc19d40bf85560aa405f825105c6032e1758a24817f0aac1548a9b00a62aba04ec52308b600342c7404383d6010a01ac281019500be01a802e808712f404e402f8dae034436380bf0d7e010c36d826901f2194c15582a9055e033433b80db0ba615b4369802f0a15033636b8237046608ec35486b10cca09dc06640db862e0bac1788a8c81a30e2c36940cd83d60344103869d023a073433e40cb84ca0fd41fc40c583d208bc26a8114817f03fc02140bb819a00fa04fc28f165102061478ae080cb0ea415c405385e20e72028c11d04ea0b1c56c404d85e6288a021c0090c8100f60f5827517c900d61c686d28063148c1d58ad6805f12b41b3402b87e6053a012c04500522e22003c4c717a5000e28285a48003009400082a7049a096c0018301085d000e001802b000e2722015c00300021034292852106ca010a003c001004a0a9c126825b158d000e0018001075a127403289a70846125c4d7400385960d14293800105521494206803500020eb420680030836125c44284231119000e24d8007004a031424e8497005e27944ad800301b6027c015402f80020eb400380250846274c4a980db013e22ca015cb411175000e0b0895a8003000424d8002800300bc000803d0062274a000c02b00060d1405d8001000e009402689a7061205ec3d2404d8002000c0128401005e26ac24789af0c1a147c4dc402b8002013401e8003068a02ec24d802b135501364428031893a000a017c003068a02ec0154003800200c40018885007a21f2001c031005e000400189a70002039a001c03d006200bc003802504be0954028804d0006254a028c03d02c201444a94031805e12640008053130626ac43e802501b622b40188081134e101c003852502f602fc24a89af0056032c4a582b716660dba065cbdb06921982040c02501b622b420380070a4e148409683bd033221f4040894b06921812040c0bf02c2011c1b785730ae215942ea82b1059e234419589ae80a7001c01285270a4a0434155803d00a6262c4e980db080e22cc18c83e30062254c207842d13ae06cc4428161017e011c5d04053864e009412f825500a60134039c16300e5014e003810d00a60f2420383190101014e2fc85d5021a12544f284070632256c097832911bd0146012804f84be0954026caff077d00be29385210176013400089a3007a00ba000c00105960c3c0288001009e0b2c01283a307360cec521894f02be25ba028c00101760b2c0128527074614941cd8523021a014c028840108460f8c0098b7509160cec52180af04aa148c36881ef0c9d014600080bb0056014402ac49b13a50146000805305960144027802514860154039c17b10e1)))) (q (q (ReplayFast.packedGroup 6 0xc5200bc29b002d015e14a8bf280970ea41a5857880230044025402b802200aa012c0110049005e008801680ab004402b404f80220152023c011009d00b6008802c808b0044023404180220112018c011008100a60088030804f004401440218022009a00cc0110041000e00180118032076c008401984de006432e805f03ba195a00cc01900bf066400840598242068a029c3fd07f614aa025c295032606fc0a5852104f2012c01880e90679012e13c8521052a064c1a08b0f00c101261768052807f0a540fb400784ee001a01bc3d7009100b614b804a80570d340358b1701d603a416c807d00060afc58f402386160d340dc401f81aa174200dc379007d005e2a38058802302641ee83d7021e0444089810d0022005c13882fd034e116c0068023003600ac00f848b054200b401b80c7011500de0448a4f03622a2a016c0ff0c51008e08881130a460a4c131401b8d42006c0ec8644803709c401140178022006c00b401f8a4201da00dc1d703c209bc32c401780221a240ea826f0cb9004604c810f02220434008801700361aec04281a7048e07d200dc63300561b0200bc1ad01320f741e7810f02220434040807304e2027c29080cd0002069c16f846b063a0cd400b8395006d005e087810d002e017c48f802d128d005e494802d1305004604c80af002202ec03440118202004400b801f0036074a04cc0190ce209bc0f0865680470f741e78111021a069c01182fc812b07a406b4073851e02f2015c02b0166148405f827900e62b7c05e811680e702cc04a82a1013a01ca04ac0990532025204cc02b05fd02560f281d90d11022e00b801b01ea02c2015c0b30056027404a402b81661554008801b012a00ac05d808a812b04440868073012a00aa039c111021a09cc0d3801880d302dc36c403784e2055c0878081051e0bf405e8b13006d00fe000806a805700ac0f281dd0c4d00ae31981df0ce100660158019048e00fa015c019052200ac147864d0c96072c1378648805700641478293005601cc340402b803203fc146829304f60f5c1f0810d01ba02b4279810301a2039c03480990c8600ac313406983d21664034867a815b03fc06e8019051a034405680e78cde073c31840d18cda073c31640ad81fe07a4068859901321914056863e81a30064146827b01a201a4056867881bb006414786690d421a0c06e80ad0d290376146828f0d0a0a4c1eb83e1021a13cc015869e81a31ad433f81f30d5502260da81b3149501ce0e886a48057134c135822f050a066c5394019803201cc07f83cf0a420f74008801b011211b401540738032148433f403f822604341034037821e04340398037126100660888113003209cc01f401981a209bc00c865701fe078c313401984de004400d86670342006407f80888033043c086819f0032057c520403f84c603fc01f40d1817e0344086810f07ba0f3c236815a81a3043c086818101fe189205fc26f03c6077c32b403f8022005c00d8089007d02f6088811304e20bf417c8262817711a413c82fc816f0404057c1e503c209bc312409d8022006c04480390389025613c81a680f71564575405d89da017203cc3f101e101b60cb830c80cf0d342c5406183262be40df8add013a069a02ec3af0a79016e2a382770a5901661d585410a8600962158aeb08aa0092002c005041d015e00281ae80ab00141e1404f800a048a025c0050481012600282da808f001403c4045800a079a020c005154500c6002807a805300142a74027800a14ba012c0050ac1008600283e28007001401040018006106401284370006146c0bb80290002096c12682090a42009c3ca4029804a10dc000818a804b0094001851f0831009e0008027124624ec10088e6804f23ec0ff820311d100960018001126225cc0b5824d04b622140c58029008a08244ed81ff178a1e3c2cf85d5004a00c44c5802705de013c4de4031800224c40188777033e06740204025910a0004498897302d6149c2918953008e2d1416789df13ae012c21589a7004a04e2022c00103162214498897302d6011403389bd00ae01244a9804b015e277a024c65f0632100c02a4045800224c4442897302d6269c02c8049008a262c0c188f480b30114013405785de01144c5404b92a60004498802912e605c429282550a46096c21889110442085427984fd0a1a16944ed404580021494126852104b61024103851b0995010645982cd13a500de0b7815912a500ae0008037005624d201bc19f033a22da018c00104be09340d382cd006100ae0d088a2804b06b424540039132000c012802b13c2010401b800100da24fa020c001127e00ac4f08003004a2264022804100da26e2022c02b140227844bf8001127e22644b1805d0b5a2c140b988fc808328040228041086a0cda022c02b13c2000c0128899000224fc03689b9008a062c4964045804a25fc000893f113205c44b18187009500ae001802b080a2802015c005000601044bf8001127e22640b880290a4e096c1cf802b0a3a27fc5e2859f0baa01744b1810f08520ce40a9402b92fe039c00180250002093412d80d10412201c10c891a804b25fc27e8025017e280428080d113fd009627e897f0002149412685210a46096c4f0850507a627fc27983c70175000e44c805913c2015c087802513720c64000893f12fe) (q (ReplayFast.packedGroup 6 0x13602681e510590136081884480930404422404783ca1b8a01fc03f102e040c40e403f807e040440e403380c6001a015c00901fe001a014c009000f001c01487150e8602343a740298042001c0fc8032800f001c010c0390209001e014803900921c74010870f000e1c5402386e90e9a013c3a883730516134437a861d047210ec0504021809e00a43a680390dd2001c38a87510aae061430e856d0e86011c026802107161cba010c4d100560804010404d89a2061430d85950e8618742b6826d01da01d439d80690e5e00ac01084ad03f62b6c0268704800f001c027c5490e9d001e024871d0052155c0038742809300e4374874f0a921d441978047802e0df43a1402980921c9c02380b90051012607d8047820a011c044874e808f041401985530e9d01160c58be3030100c61858030808307640f287f0807f079438b403981fa03ec05c803903ca00fa01cc0fd01f202e407d8038807f03e401f401d808201e4024801c804b1354012404386da0892020c07900820bbc1708a2e8083289c1748a9c804f0404001401380ba01f2006c25d0496003422d80c0802300142ad4003800a213400880ff0006001400988508023021401380a901fe014400840358202210200fc54b003e0a6c5ae401f81022fba001c003000a2102001c0350202001400f80f91026215c3b88003014e2092001c00503ae1ffc00180ae803f0404002881310ae217c132828101f21dc40eb80410ffe007c11a87b303ba02643ef40419026050404a8824806b077401a804302021f7c42f81d717ce1ffa01ac043008a00d4020810110a901060218045006a03e4080876f0fba029c0eb88230ffa026410280410ba20af201ac0350202215a022c0430202204a021c10100090106039883f101208e43d1403f856600e638781d70e4d00c61d483a68053075c3874027869a033a012c4d10f3d008e5628ab706d6298200dca5f06d62aca009c01b04c2004a008c0bd01750016002802301fe0042011c08508d2019a00cc2bb047e11ba002c0f90046001407f87c8800b0014011803e800b0064011804701fe02c407f802900460014022884300860272002c0ff0052008c41f800510861564013833308ba206401884d302862afc0c4809300dd001607f82770a420a6c41a84c704220364012825704b2028c05280048033008c01f8039008e03fc01180b1004600a400c8819008a015c4214019827e2fdc0a38181088204640998083003201b422a84570649006602080188073008c01c803f81fe1daa01cc04701fe008c404883f007200fc40c40398072008c058404781fe008c0e887f4807f031441a837d1071008e07c81dd007e1f0c02387d504d21d6c02787e1065e1f6c01180ab04660e143ee403f808e00e401f404783ba02b2013c277062201ea012c29b04ee03641d083590a4211fc2428025008e0154013835b0c1214ec298836704b22ef2039c29d00ed013e1d880a900e5011614d854507b201140278249011e011c0368018811f15142588396808b0f44242804480ef01dc05b881080e71224039401f803e0a7a014c84d0023004407c876c802320c405f884f04d2075c3fb81dd0faa004440f832f109200a40558475070a023c4254029845a08c440580290f5902fe05f883117ce075c3fb40bf906207743ea40af83c21eca050c56d0a11027640c8057865e02fa01fc1dd015d00a6069802880730cfc01f400389c60634050813f03e2060401c8057014602740014077825608dc3d84029832601dc01440bf870a20e205dc0bb0fe902f60f081d70f1902ee0ea87a2816f08ec3c940b183b61e8a057c1e10efd02b60eb87ba80570a2c268861d0ada00aa020c295027e0104094408f84fe134c1198abf17d2024c30e8621038616fc2b78135011e0872053c22d00d501962698064813f09e423283fd0a61016613c846500b1021e04386f6813b049c0234099832600fa044c55301b50046054801080d70a0c035408783ca021a01cc295007100c613b80310a5900a60148ad8810f07640ef87b880bb120c02e407f84fe063a03cc2510092032c54d4077823a071a037c423038500e609f8128806f022404c806f00f2005c01c883d01fa1da414387f300ee0c2c1a583a90a422b6c234809b16120b24043807f10660d8c01380e9006d00e604c806f00f2005c2a3803900ed026600b81e5105d022e00a82dc808b01141ae408983ca005a040c4dd008d01f6232845f003101e603c810310ad01e600b81e510750196092806480ef077c03b406f820a005c05c806e80ef07943e3406f83b207943f940218872142200bc0170dce01dc39280b90101005e010872500f21d2413c806f00fa005c040c1d70e1901f601080ee80f3008403e872480431d2403780210e8d01be037870d03ae1c9403bc1030e8d01be3a580790e4a01f403b871300f21c9403781e1045a1bcc072871a80ef01e4392807700fb0774381407780f21c9403b81e10de501e63a48273051e0a8c2aa874680df06b40f081dd0de61c0c072871b00de1c4c03bc11d04ea068c39c84690e9101be13f826503d202ac33b807908ee174406f859709b203cc037810b150101ce1a68ba880d709a4070807880d30c2c11e40258a720092011c4750152008a030c54715ed00ae21c8506802701ac01580a70025017e16182c10016) (ReplayFast.packedGroup 5 0x124388873f00a21cf40328719002e004c02e86e500921c4439f80510e7a09a414e80070cee17440268736802f08ec3788333007a087a009c01300921c440ee86ff007a078437840138e820124388805d0dca001c38c801f0e7a08cc03580170e7e151c0198aed096e004c01a401f80921c4400381dd0dfe075c3858303003d012639b800700e2017437280730e461cfc11b807f0ba2174c026856d0e82151c1be8017018a1c6406484cf070e0122038c73d071a1cda01ac1dd0069017607e8006806b001c1c487008043113c5b58003800600461dc8029000a0d34426400387fa0fec00880030a5604041c480090e89000e2008035012200441fd8029158200140cf80030fbd00461dd802b08820044010401d803a2a9a01ac44300de0d141ff83fb07fa00d402e800706be2c2439f405d81fe00d6221806f00ba009e0038005006a009c0ee87de80bb110c037834507fe0fec080805d00e21cfc04f81dd0dfd01c61ff83fb16110176584872280b72a9c51c803f1579016602d805900da01a450f405b951e287401f8a9280b3286402b8a9080ab29740368a5a80a7014c02d80631455014e519806d1541012602a8508803b28e402e8ab2801300741c88008803b0074015810300390116514805b146101065528ab100ba28da00ec075003a02cc038839300f20ee41dd820d088e01142118429023a021c0e182c5018500760388075003a01c41c983890082111c1dd805300ed010603883890082016403a81430846070c1e38071072602cc02282c50772012202cc071071201040388393071201d403c83bb00ee016413c8447146a14b203cc07100ea00761c08389077206240c5811f003901d603a8071816601c40824075871201d2038c0fd017200ac038407783ca20da012c0250f36135c3db407583ca078c3d040738206001a01fc2f1007d01be1a3803e80db0bbc01f406985da00fa033c2eb007d018e174803e80c30b9c01f405d85ca00fa02dc2e1007d015e179803e80ab10e401f404f860a013a01ac0350e5100ce02d803280a309f4019401d87ca0072027c3890c0d01261dd80c280670014019401d8612007401fc047007e01241c4882a8093011c01f8828808f040c015403f80a2040457181dd03ca00fc028804702021cd2023c05100c21ccc5f387d0807f078402a803f03ca1bba01fc051072600fc02a804701fa014201fc04900aa015c01f8ae301ca013a02bc0650091013e14a8333027e015c02785d10c2e0fbc07182570455015e11b81dd0f790156080805180a207943974051800607743e7404f8cee025c13387bc809b185c1458377006d012602680490e61))) (q (ReplayFast.packedGroup 4 0x9402f4007800a00f401a80470002007c0158039002200dc009801b00b6047c1138033000e009401f8059008600ec28180511555009608f803307ca003c02480248087047c10c821b00b22504007403b80de1c7a00dc013008e001401c80370022007c01a801a8027004400f80350066008400180130013012c0044015816a00542544025830e06541138024801f00ec5de8bcd009a003c005804280a7001c02d405180da01a451e4027804e2aec51d80631569013618982448093094c16b4023803e008a01fc04d00aa00fc02b8a588047008c028804900c628f2011cabd1566019c51c401b8046009c00d804980c2014201dc049006200ec27a83cb078e022c1b04045807a001402f4027804e28c402b8ab080830104022806d00c62a7a028cab700ae28ca027c005006613c2026ca0b140e01a45064003884e000a004c04f001100c601880088097012c00440498136002201ec389001100e60808008806b0e44004403387260022015c3b5001100a6014802b146e01a451d402b807e01b455d4029955228a402b8aa4804f01840338a36803f0eec004400780de001a00ecb030011000e2278003088d00260158009004d00161c0802901fe0df401c8105000a214200bc44f0006119a009c0530039001e00380730e45001e02e86e50026) (q (ReplayFast.packedGroup 3 0xb74005800900020aec27a8b0900a500060198005006a000400f8003000e004401e8015023e005c01c837b0062011402940098066001401a8001003e000c0038011007a0054004843105ba002c08f803900562f34006837b00620e9c52b832d005e013a006c2bb047e11ac236801d00620694006400988620024007852d049609e40ae80310031003e20184a3173200b427b400988622bac295815d0b51001e01a80110066000c00b80228007004401a8033000200f40028007001e008400180090081003e008802b0052009c02f800f13ba272c02b8892800f011c0028039006e00ac00f8035000200f4009801b000e) (ReplayFast.packedGroup 0 0x1a8033007a001400f80390022000c00b80070862))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21137 : (runProg 6 (evenMask 217) (s21137,get4 s21137 0) p21137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h46 h56 h64 h76 h80 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5580 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1323,(R Z6712 u64 64),Z1323,Z1323⟩,(R u113 Z2552 113),Z3825⟩,⟨⟨Z285,(R Z6000 u68 68),Z285,Z285⟩,⟨(R u29 Z1557 29),Z7544,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u103 Z2829 103),Z4366⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z6242 u75 75),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,(R u108 Z1855 108),Z3056,(R Z4806 u42 42)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z6534,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u108 (R u76 Z2275 76) 108),Z3382,Z5324⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5697,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z6834 u68 68) u92 92),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u49 Z2591 49),Z3886⟩,⟨⟨(R Z323 u39 39),Z6046,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u80 Z1642 80),(R Z7740 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2895 49),(R Z4414 u62 62)⟩,⟨⟨Z922,(R Z6358 u92 92),Z922,Z922⟩,(R Z1972 u110 110),(R u109 (R u93 Z3141 93) 109),Z4849⟩,⟨⟨(R u24 Z1111 24),Z6570,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u109 Z2324 109),Z3489,(R Z5366 u42 42)⟩⟩,⟨⟨⟨Z88,(R (R Z5745 u48 48) u62 62),Z88,Z88⟩,⟨(R Z1438 u12 12),Z6946,(R Z1438 u12 12),(R Z1438 u12 12)⟩,Z2669,(R Z4032 u48 48)⟩,⟨⟨Z366,(R Z6100 u64 64),Z366,Z366⟩,⟨Z1759,(R Z7811 u64 64),Z1759,Z1759⟩,Z2988,(R Z4546 u62 62)⟩,⟨⟨Z968,(R Z6406 u92 92),Z968,Z968⟩,(R u103 Z2028 103),Z3260,(R Z4875 u38 38)⟩,⟨⟨(R Z1196 u88 88),Z6612,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2497 49),Z3581,(R Z5438 u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5954 u68 68),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z7387 u64 64) u75 75),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2770,Z4276⟩,⟨⟨Z531,Z6158,Z531,Z531⟩,Z1819,Z3030,(R Z4732 u62 62)⟩,⟨⟨(R u24 Z995 24),(R Z6446 u64 64),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2133,Z3320,(R Z5230 u48 48)⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R Z6672 u64 64),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u113 Z2519 113),Z3639,(R Z5502 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5603 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1355 u92 92),(R (R Z6770 u68 68) u75 75),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2556 113),Z3856⟩,⟨⟨(R Z294 u78 78),(R Z6012 u68 68),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1568 29),Z7625,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u103 Z2833 103),Z4378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6256 u75 75),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1867 u68 68),(R (R Z3077 u44 44) u64 64),Z4816⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z6546,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u108 (R u76 Z2281 76) 108),Z3417,Z5330⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5710 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z6846 u68 68),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u113 Z2605 113),Z3994⟩,⟨⟨(R u103 Z336 103),Z6062,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7757,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2933 113),(R Z4452 u48 48)⟩,⟨⟨Z926,Z6368,Z926,Z926⟩,(R u103 Z2010 103),Z3195,(R Z4857 u62 62)⟩,⟨⟨(R Z1143 u88 88),Z6582,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3496,Z5381⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5802 u38 38) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1485 93),Z7087,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2676 u120 120),Z4190⟩,⟨⟨Z383,Z6118,Z383,Z383⟩,⟨Z1763,Z7846,Z1763,Z1763⟩,Z2993,Z4588⟩,⟨⟨Z972,Z6414,Z972,Z972⟩,(R u103 Z2057 103),Z3294,(R Z4892 u62 62)⟩,⟨⟨Z1200,Z6620,Z1200,Z1200⟩,(R u113 Z2507 113),Z3589,(R Z5459 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5966 u68 68) u75 75),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z7495,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2780,Z4314⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6192 u74 74) u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1825,Z3037,(R Z4779 u48 48)⟩,⟨⟨Z999,(R Z6498 u92 92),Z999,Z999⟩,Z2189,Z3326,Z5262⟩,⟨⟨(R u29 Z1255 29),Z6680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2524 49),Z3645,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5644 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z6798 u68 68),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2577 49),Z3866⟩,⟨⟨(R Z299 u78 78),(R Z6020 u68 68),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1582 93),(R Z7691 u92 92),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u56 (R u24 Z2844 24) 56),Z4383⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6272 u75 75),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u103 Z1912 103) 109),(R u108 Z3081 108),(R Z4829 u38 38)⟩,⟨⟨Z1065,Z6554,Z1065,Z1065⟩,(R u108 (R u76 Z2286 76) 108),Z3430,(R Z5345 u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5720 u38 38) u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1418,(R Z6854 u68 68),Z1418,Z1418⟩,(R u113 Z2615 113),Z4002⟩,⟨⟨Z347,Z6078,Z347,Z347⟩,⟨Z1712,Z7774,Z1712,Z1712⟩,Z2973,(R Z4496 u48 48)⟩,⟨⟨Z933,Z6380,Z933,Z933⟩,(R u103 Z2019 103),(R Z3209 u110 110),Z4865⟩,⟨⟨(R u24 Z1154 24),Z6590,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3503,(R Z5409 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5845 u42 42) u48 48) u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1490 93),(R Z7207 u74 74),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2680 u120 120),(R Z4234 u48 48)⟩,⟨⟨(R u1 Z408 1),Z6136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1789,Z3005,(R Z4620 u38 38)⟩,⟨⟨Z985,Z6426,Z985,Z985⟩,(R u103 Z2065 103),Z3302,(R Z4897 u48 48)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z6654,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u113 Z2511 113),Z3614,(R Z5471 u62 62)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5980 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1528 93),(R Z7517 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2784 u120 120),Z4326⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6202 u74 74),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1834,Z3046,(R Z4790 u38 38)⟩,⟨⟨Z1003,(R Z6510 u92 92),Z1003,Z1003⟩,(R u108 Z2223 108),Z3351,(R (R Z5305 u48 48) u62 62)⟩,⟨⟨(R u93 Z1292 93),(R Z6688 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2528 49),Z3756,(R Z5535 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5658 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1370,(R (R Z6829 u68 68) u92 92),Z1370,Z1370⟩,(R u49 Z2587 49),Z3881⟩,⟨⟨Z308,(R (R Z6028 u64 64) u68 68),Z308,Z308⟩,⟨(R u93 Z1593 93),(R Z7725 u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u56 (R u24 Z2853 24) 56),(R Z4402 u48 48)⟩,⟨⟨Z906,(R Z6288 u75 75),Z906,Z906⟩,Z1963,Z3089,(R Z4840 u38 38)⟩,⟨⟨Z1095,Z6562,Z1095,Z1095⟩,(R u109 Z2319 109),Z3462,Z5357⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5738 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1428,(R (R Z6862 u64 64) u68 68),Z1428,Z1428⟩,(R u56 Z2645 56),Z4012⟩,⟨⟨Z357,Z6086,Z357,Z357⟩,⟨Z1749,Z7789,Z1749,Z1749⟩,Z2983,Z4516⟩,⟨⟨Z959,Z6390,Z959,Z959⟩,(R u103 Z2024 103),Z3242,(R Z4870 u38 38)⟩,⟨⟨Z1192,(R Z6600 u64 64),Z1192,Z1192⟩,(R u108 (R u80 Z2479 80) 108),Z3547,Z5420⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5856 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1494 93),(R Z7354 u75 75),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2731,Z4258⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6150,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R u103 Z1809 103),Z3023,(R (R Z4702 u48 48) u62 62)⟩,⟨⟨(R u24 Z990 24),Z6434,(R u24 Z990 24),(R u24 Z990 24)⟩,(R u109 Z2110 109),(R Z3315 u120 120),Z5212⟩,⟨⟨(R u56 (R u24 Z1211 24) 56),Z6662,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u113 Z2515 113),Z3632,(R (R Z5479 u38 38) u62 62)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5992 u68 68),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1535 93),Z7540,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u56 Z2796 56),(R Z4342 u42 42)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z6218 u74 74),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1847,Z3050,Z4801⟩,⟨⟨(R u24 Z1007 24),(R Z6520 u92 92),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u108 Z2270 108),Z3357,Z5316⟩,⟨⟨Z1307,(R Z6698 u64 64),Z1307,Z1307⟩,(R u49 Z2532 49),Z3793,(R (R Z5567 u42 42) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5588,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1327,(R (R Z6730 u64 64) u68 68),Z1327,Z1327⟩,(R u113 Z2553 113),Z3848⟩,⟨⟨Z286,(R Z6006 u68 68),Z286,Z286⟩,⟨(R u29 Z1565 29),(R Z7545 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u103 Z2830 103),Z4370⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6244 u75 75),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1856,Z3061,Z4807⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6536,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u108 (R u76 Z2277 76) 108),Z3384,(R Z5325 u62 62)⟩⟩,⟨⟨⟨Z35,(R Z5699 u48 48),Z35,Z35⟩,⟨(R Z1408 u92 92),(R Z6839 u68 68),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2602 113),Z3981⟩,⟨⟨Z329,Z6048,Z329,Z329⟩,⟨(R (R Z1654 u88 88) u92 92),Z7742,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2921 113),(R Z4416 u62 62)⟩,⟨⟨Z923,(R Z6360 u92 92),Z923,Z923⟩,(R Z1974 u110 110),(R u109 (R u93 Z3147 93) 109),(R Z4850 u38 38)⟩,⟨⟨Z1114,Z6572,Z1114,Z1114⟩,(R u109 Z2325 109),Z3491,(R Z5368 u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5746 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1469 29),Z6951,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2670,Z4038⟩,⟨⟨(R u24 Z369 24),(R Z6102 u74 74),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1760,Z7835,Z1760,Z1760⟩,Z2989,(R Z4556 u38 38)⟩,⟨⟨Z969,(R Z6408 u92 92),Z969,Z969⟩,(R u103 Z2029 103),Z3261,(R (R Z4884 u42 42) u48 48)⟩,⟨⟨(R Z1197 u88 88),Z6614,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2498 49),Z3582,(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5958 u68 68),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1499 93),(R Z7390 u75 75),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2777,(R Z4294 u48 48)⟩,⟨⟨(R Z533 u12 12),(R Z6168 u64 64),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1821,Z3032,Z4774⟩,⟨⟨(R u24 Z996 24),(R Z6448 u64 64),(R u24 Z996 24),(R u24 Z996 24)⟩,Z2170,Z3321,(R Z5242 u48 48)⟩,⟨⟨(R u56 (R u24 Z1220 24) 56),Z6674,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u113 Z2521 113),Z3641,(R Z5514 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5620 u38 38) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z6771 u68 68) u75 75),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u113 Z2557 113),Z3857⟩,⟨⟨(R Z295 u78 78),(R Z6014 u68 68),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1569 29),(R Z7629 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2835 u120 120),Z4380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6258 u75 75),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u103 Z1899 103) 109),(R (R Z3078 u44 44) u64 64),(R Z4817 u38 38)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z6548,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R u108 (R u76 Z2283 76) 108),Z3420,(R Z5331 u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5712 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1412 u75 75),(R (R Z6847 u64 64) u68 68),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u113 Z2612 113),Z3996⟩,⟨⟨(R u103 Z342 103),Z6066,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7758 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2942,(R Z4462 u62 62)⟩,⟨⟨Z927,Z6370,Z927,Z927⟩,(R u103 Z2013 103),(R Z3205 u110 110),(R Z4861 u42 42)⟩,⟨⟨(R Z1145 u88 88),Z6584,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2411 109),Z3498,(R (R Z5383 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5808 u38 38) u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1487 93),(R Z7106 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2677 u120 120),Z4194⟩,⟨⟨(R u80 Z388 80),(R Z6126 u92 92),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1765,(R Z7848 u64 64),Z1765,Z1765⟩,Z2994,(R (R Z4602 u38 38) u48 48)⟩,⟨⟨Z979,Z6416,Z979,Z979⟩,(R u103 Z2058 103),Z3296,Z4893⟩,⟨⟨(R u24 Z1202 24),Z6622,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2508 113),Z3591,(R Z5464 u38 38)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5968 u68 68) u75 75),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1505 29),Z7496,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2781 u120 120),Z4316⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6194 u74 74),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1828,Z3038,Z4784⟩,⟨⟨(R u24 Z1000 24),(R Z6500 u92 92),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2209,Z3328,(R Z5263 u48 48)⟩,⟨⟨(R u93 Z1281 93),Z6682,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2525 49),Z3647,(R Z5527 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5645 u48 48) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R Z6801 u68 68),Z1360,Z1360⟩,(R u49 Z2578 49),Z3868⟩,⟨⟨Z300,(R Z6022 u68 68),Z300,Z300⟩,⟨(R u93 Z1583 93),(R Z7706 u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u56 Z2846 56),(R Z4388 u38 38)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6274 u75 75),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1956,Z3083,Z4832⟩,⟨⟨(R u93 Z1070 93),Z6556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u108 (R u76 Z2287 76) 108),Z3451,(R Z5347 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5732 u42 42),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1420,(R (R Z6855 u64 64) u68 68),Z1420,Z1420⟩,(R u113 Z2616 113),Z4006⟩,⟨⟨Z353,Z6080,Z353,Z353⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7775 u64 64),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2976,Z4504⟩,⟨⟨Z934,Z6382,Z934,Z934⟩,(R u103 Z2021 103),Z3211,(R Z4866 u62 62)⟩,⟨⟨(R u24 Z1155 24),Z6594,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3505,(R (R Z5410 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5846 u42 42) u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1491 93),(R Z7285 u74 74),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2682 49),(R Z4236 u48 48)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z6138,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R Z1791 u39 39),Z3006,(R (R Z4656 u42 42) u48 48)⟩,⟨⟨Z986,Z6428,Z986,Z986⟩,Z2069,Z3303,Z5193⟩,⟨⟨(R u24 Z1207 24),Z6656,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u113 Z2512 113),Z3616,(R (R Z5474 u38 38) u42 42)⟩⟩,⟨⟨⟨Z244,(R (R Z5986 u68 68) u92 92),Z244,Z244⟩,⟨(R u93 Z1530 93),(R Z7520 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2786 u120 120),Z4332⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6210 u74 74),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1837,Z3047,Z4793⟩,⟨⟨Z1004,(R Z6512 u92 92),Z1004,Z1004⟩,Z2229,Z3352,(R Z5306 u48 48)⟩,⟨⟨(R u93 Z1293 93),Z6690,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2529 49),Z3763,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R (R Z6830 u68 68) u92 92),Z1380,Z1380⟩,(R u49 Z2588 49),Z3882⟩,⟨⟨Z314,Z6030,Z314,Z314⟩,⟨(R u93 Z1594 93),Z7733,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 (R u24 Z2856 24) 56),(R Z4403 u48 48)⟩,⟨⟨Z907,(R (R Z6292 u64 64) u75 75),Z907,Z907⟩,Z1966,(R u108 Z3090 108),Z4843⟩,⟨⟨(R u24 Z1096 24),Z6564,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 Z2320 109),Z3463,Z5360⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5741 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1431,(R Z6872 u68 68),Z1431,Z1431⟩,(R u56 Z2646 56),(R Z4013 u38 38)⟩,⟨⟨(R u24 Z359 24),Z6088,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1751,Z7806,Z1751,Z1751⟩,Z2984,(R Z4518 u38 38)⟩,⟨⟨Z960,Z6392,Z960,Z960⟩,(R u103 Z2025 103),Z3245,(R (R Z4871 u38 38) u48 48)⟩,⟨⟨Z1193,Z6606,Z1193,Z1193⟩,(R u108 (R u80 Z2480 80) 108),Z3563,(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5866 u48 48) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1495 93),(R Z7356 u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2734,Z4265⟩,⟨⟨Z524,Z6152,Z524,Z524⟩,(R u103 Z1810 103),Z3025,(R (R Z4704 u48 48) u62 62)⟩,⟨⟨Z991,Z6436,Z991,Z991⟩,(R u109 Z2115 109),(R Z3316 u120 120),(R Z5217 u48 48)⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z6664,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R u113 Z2516 113),Z3633,(R Z5494 u48 48)⟩⟩,⟨⟨⟨Z276,(R Z5994 u68 68),Z276,Z276⟩,⟨Z1553,Z7541,Z1553,Z1553⟩,(R Z2813 u39 39),(R Z4350 u48 48)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z6224 u74 74),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u108 Z1849 108),Z3051,Z4802⟩,⟨⟨(R u24 Z1008 24),(R Z6524 u92 92),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u108 Z2271 108),Z3359,Z5317⟩,⟨⟨Z1311,(R Z6700 u64 64),Z1311,Z1311⟩,(R u113 Z2549 113),Z3794,(R Z5572 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5593 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1329,(R (R Z6766 u68 68) u75 75),Z1329,Z1329⟩,(R u113 Z2554 113),Z3852⟩,⟨⟨Z289,(R Z6008 u68 68),Z289,Z289⟩,⟨(R u29 Z1566 29),Z7559,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2831,Z4374⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z6252 u75 75) u92 92),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u108 Z1858 108),Z3067,(R Z4808 u48 48)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6538,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u108 (R u76 Z2278 76) 108),Z3385,Z5327⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5700 u48 48) u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z6840 u68 68),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u113 Z2603 113),Z3986⟩,⟨⟨Z332,Z6050,Z332,Z332⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7746,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2927 113),Z4418⟩,⟨⟨Z924,Z6362,Z924,Z924⟩,(R Z1975 u110 110),(R u109 (R u93 Z3150 93) 109),Z4853⟩,⟨⟨Z1140,Z6578,Z1140,Z1140⟩,(R u109 Z2326 109),Z3493,(R Z5373 u38 38)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5780 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z7015 u64 64),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2674,(R Z4042 u62 62)⟩,⟨⟨(R u24 Z372 24),(R Z6106 u75 75),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1761,(R Z7842 u64 64),Z1761,Z1761⟩,Z2990,Z4568⟩,⟨⟨Z970,Z6410,Z970,Z970⟩,Z2030,Z3291,(R (R Z4887 u42 42) u62 62)⟩,⟨⟨(R Z1198 u88 88),Z6616,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u49 Z2505 49),Z3585,(R Z5455 u38 38)⟩⟩,⟨⟨⟨Z164,(R Z5960 u68 68),Z164,Z164⟩,⟨(R u29 Z1501 29),(R Z7490 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2778,(R Z4296 u48 48)⟩,⟨⟨(R Z536 u12 12),(R Z6178 u74 74),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1822,Z3034,(R Z4775 u38 38)⟩,⟨⟨Z997,(R Z6494 u92 92),Z997,Z997⟩,(R u108 Z2176 108),Z3323,(R Z5253 u48 48)⟩,⟨⟨(R u56 (R u24 Z1221 24) 56),Z6676,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,Z2522,Z3642,(R Z5516 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5635 u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z6773 u68 68) u75 75),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u113 Z2558 113),Z3860⟩,⟨⟨(R Z297 u78 78),(R Z6016 u68 68),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1580 93),(R Z7688 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2841 56),Z4381⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6262 u75 75),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1905 109),Z3079,Z4820⟩,⟨⟨Z1042,Z6550,Z1042,Z1042⟩,(R u108 (R u76 Z2284 76) 108),Z3422,(R Z5335 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5714,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1414,(R Z6848 u68 68),Z1414,Z1414⟩,(R u113 Z2613 113),Z3998⟩,⟨⟨(R u103 Z345 103),Z6068,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7761,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2946,Z4476⟩,⟨⟨Z931,Z6372,Z931,Z931⟩,(R u103 Z2015 103),(R Z3207 u110 110),Z4862⟩,⟨⟨Z1148,Z6586,Z1148,Z1148⟩,(R u109 (R u103 Z2419 103) 109),Z3500,(R (R Z5385 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5809 u38 38) u48 48) u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1488 93),Z7165,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2678,Z4198⟩,⟨⟨(R u80 Z394 80),Z6130,(R u80 Z394 80),(R u80 Z394 80)⟩,(R Z1787 u39 39),Z2996,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z982,Z6418,Z982,Z982⟩,(R u103 Z2060 103),Z3297,(R Z4895 u48 48)⟩,⟨⟨(R u24 Z1203 24),(R Z6626 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u113 Z2509 113),Z3596,(R Z5466 u42 42)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5974 u68 68),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7514 u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R Z2782 u120 120),Z4318⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z6196 u74 74),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1830,Z3042,Z4785⟩,⟨⟨(R u24 Z1001 24),(R Z6502 u92 92),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u108 Z2217 108),Z3333,(R (R Z5280 u38 38) u48 48)⟩,⟨⟨(R u93 Z1286 93),Z6684,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2526 49),Z3649,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5646 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1368,(R Z6809 u68 68),Z1368,Z1368⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨Z302,(R Z6024 u68 68),Z302,Z302⟩,⟨(R u93 Z1590 93),(R Z7707 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 (R u24 Z2847 24) 56),(R Z4394 u42 42)⟩,⟨⟨Z883,(R Z6278 u75 75),Z883,Z883⟩,Z1957,(R u108 Z3084 108),(R Z4833 u48 48)⟩,⟨⟨(R u93 Z1082 93),Z6558,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u108 (R u76 Z2288 76) 108),Z3452,(R Z5350 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5733 u42 42) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1424,(R Z6857 u68 68),Z1424,Z1424⟩,(R u113 Z2617 113),Z4008⟩,⟨⟨Z354,Z6082,Z354,Z354⟩,⟨(R Z1735 u38 38),Z7785,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2978,(R Z4506 u62 62)⟩,⟨⟨Z936,Z6384,Z936,Z936⟩,(R u103 Z2022 103),(R (R (R Z3234 u47 47) u61 61) u64 64),Z4867⟩,⟨⟨(R u24 Z1158 24),Z6596,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u108 (R u80 Z2468 80) 108),Z3506,(R Z5411 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5854 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1492 93),(R Z7312 u75 75),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2708 113),(R Z4248 u62 62)⟩,⟨⟨(R u14 Z465 14),Z6146,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u103 Z1796 103),Z3009,(R Z4676 u48 48)⟩,⟨⟨Z988,Z6430,Z988,Z988⟩,Z2071,Z3306,Z5198⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z6658,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u113 Z2513 113),Z3619,(R (R Z5476 u38 38) u48 48)⟩⟩,⟨⟨⟨Z247,(R (R Z5988 u68 68) u92 92),Z247,Z247⟩,⟨(R u93 Z1531 93),Z7523,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2787,(R Z4334 u38 38)⟩,⟨⟨(R u80 Z758 80),(R Z6212 u74 74),(R u80 Z758 80),(R u80 Z758 80)⟩,Z1845,Z3048,(R Z4794 u48 48)⟩,⟨⟨Z1005,(R Z6514 u92 92),Z1005,Z1005⟩,(R Z2241 u75 75),Z3353,Z5313⟩,⟨⟨(R u93 Z1299 93),Z6694,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2530 49),Z3767,(R Z5537 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5667 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1382,(R (R Z6831 u68 68) u92 92),Z1382,Z1382⟩,(R u49 Z2589 49),Z3883⟩,⟨⟨Z321,(R Z6034 u74 74),Z321,Z321⟩,⟨Z1606,Z7735,Z1606,Z1606⟩,(R u56 (R u24 Z2859 24) 56),(R Z4404 u48 48)⟩,⟨⟨Z920,Z6350,Z920,Z920⟩,Z1969,(R u108 Z3092 108),(R Z4844 u48 48)⟩,⟨⟨(R u24 Z1107 24),(R Z6566 u64 64),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2321 109),Z3465,(R Z5361 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5742,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1434 u12 12),(R (R Z6873 u64 64) u68 68),(R Z1434 u12 12),(R Z1434 u12 12)⟩,Z2652,(R Z4016 u38 38)⟩,⟨⟨Z360,Z6090,Z360,Z360⟩,⟨Z1753,(R Z7807 u64 64),Z1753,Z1753⟩,Z2985,(R Z4534 u48 48)⟩,⟨⟨Z962,(R Z6398 u64 64),Z962,Z962⟩,(R u103 Z2026 103),Z3258,(R Z4873 u38 38)⟩,⟨⟨Z1194,Z6608,Z1194,Z1194⟩,(R u49 Z2490 49),Z3572,Z5433⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z5867 u48 48),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1496 93),(R Z7371 u75 75),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2768,Z4270⟩,⟨⟨Z525,Z6154,Z525,Z525⟩,Z1815,Z3026,(R Z4706 u48 48)⟩,⟨⟨Z992,Z6442,Z992,Z992⟩,(R u109 Z2116 109),Z3317,Z5223⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z6666,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u113 Z2517 113),Z3635,(R Z5500 u48 48)⟩⟩,⟨⟨⟨Z277,(R Z5996 u68 68),Z277,Z277⟩,⟨(R u29 Z1554 29),Z7542,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u103 Z2827 103),(R Z4352 u48 48)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z6232 u64 64) u74 74),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1850,Z3052,Z4803⟩,⟨⟨Z1009,(R Z6528 u92 92),Z1009,Z1009⟩,(R u108 (R u76 Z2272 76) 108),Z3373,(R Z5318 u38 38)⟩,⟨⟨Z1321,Z6704,Z1321,Z1321⟩,(R u113 Z2550 113),Z3799,(R Z5578 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z6769 u68 68) u75 75),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨Z292,(R Z6010 u68 68),Z292,Z292⟩,⟨(R u29 Z1567 29),(R Z7583 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u103 Z2832 103),Z4375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6254 u75 75),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u108 Z1861 108),(R (R Z3073 u44 44) u64 64),Z4815⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z6540,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u108 Z2279 108),Z3413,Z5328⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5701 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z6842 u68 68),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u113 Z2604 113),Z3990⟩,⟨⟨(R u103 Z333 103),(R Z6058 u92 92),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7747 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2928 113),(R Z4450 u48 48)⟩,⟨⟨Z925,Z6366,Z925,Z925⟩,(R u103 Z2009 103),(R u109 (R u93 Z3151 93) 109),(R Z4854 u48 48)⟩,⟨⟨(R Z1142 u88 88),Z6580,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R u109 Z2328 109) u110 110),Z3495,Z5379⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5781 u48 48) u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1484 93),Z7029,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2675 u120 120),(R Z4044 u62 62)⟩,⟨⟨(R u80 Z381 80),Z6114,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1762,Z7844,Z1762,Z1762⟩,Z2991,(R Z4572 u48 48)⟩,⟨⟨Z971,Z6412,Z971,Z971⟩,(R u56 Z2049 56),Z3293,(R Z4889 u48 48)⟩,⟨⟨(R Z1199 u88 88),Z6618,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2506 113),Z3586,Z5458⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5962 u68 68) u74 74),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1502 29),Z7493,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2779,(R Z4306 u62 62)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6180 u74 74),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1824,Z3035,Z4778⟩,⟨⟨Z998,(R Z6496 u92 92),Z998,Z998⟩,(R (R Z2187 u74 74) u110 110),Z3325,Z5258⟩,⟨⟨(R u24 Z1222 24),Z6678,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R u49 Z2523 49),Z3644,Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5638 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1358 u74 74),(R (R Z6795 u68 68) u92 92),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2575,Z3861⟩,⟨⟨(R Z298 u78 78),(R Z6018 u68 68),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1581 93),(R Z7689 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 Z2843 56),Z4382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6270 u75 75),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u103 Z1911 103) 109),Z3080,(R Z4821 u48 48)⟩,⟨⟨(R u29 Z1044 29),Z6552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z2285 108),Z3427,Z5342⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5719 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1417,(R Z6850 u68 68),Z1417,Z1417⟩,(R u113 Z2614 113),Z4001⟩,⟨⟨(R u103 Z346 103),Z6070,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7770,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2970 u42 42),Z4492⟩,⟨⟨Z932,Z6378,Z932,Z932⟩,(R u103 Z2016 103),(R Z3208 u110 110),(R Z4863 u48 48)⟩,⟨⟨(R u24 Z1151 24),Z6588,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2420 109),Z3501,(R (R Z5388 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5810 u38 38) u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1489 93),(R Z7169 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2679 u120 120),(R Z4220 u38 38)⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z6134,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,(R Z1788 u39 39),Z2999,(R (R Z4616 u38 38) u62 62)⟩,⟨⟨Z984,Z6420,Z984,Z984⟩,(R u103 Z2063 103),Z3300,(R (R Z4896 u48 48) u62 62)⟩,⟨⟨(R u24 Z1204 24),(R Z6628 u64 64),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u113 Z2510 113),Z3613,(R Z5468 u48 48)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5978 u68 68),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1527 93),(R Z7516 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2783 u120 120),Z4322⟩,⟨⟨Z724,(R Z6198 u74 74),Z724,Z724⟩,Z1831,Z3043,Z4789⟩,⟨⟨(R u24 Z1002 24),(R Z6504 u92 92),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u108 Z2220 108),Z3339,(R Z5304 u48 48)⟩,⟨⟨(R u93 Z1287 93),(R Z6686 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2527 49),Z3651,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1369,(R Z6813 u68 68),Z1369,Z1369⟩,(R u49 Z2586 49),Z3880⟩,⟨⟨Z305,(R (R Z6026 u64 64) u68 68),Z305,Z305⟩,⟨(R u93 Z1592 93),(R Z7708 u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 (R u24 Z2850 24) 56),(R Z4401 u48 48)⟩,⟨⟨Z904,(R Z6280 u75 75),Z904,Z904⟩,Z1962,(R u108 Z3086 108),Z4839⟩,⟨⟨(R u93 Z1083 93),Z6560,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2318 109),Z3460,Z5353⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5736 u42 42) u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1426,(R Z6861 u68 68),Z1426,Z1426⟩,Z2628,Z4009⟩,⟨⟨(R u24 Z356 24),Z6084,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1736 u42 42),(R Z7786 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2979,Z4512⟩,⟨⟨Z957,Z6386,Z957,Z957⟩,(R u103 Z2023 103),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z4869 u38 38) u42 42)⟩,⟨⟨Z1167,(R Z6598 u64 64),Z1167,Z1167⟩,(R u108 Z2478 108),Z3519,Z5416⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5855 u48 48) u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1493 93),(R Z7323 u75 75),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2719 113),Z4254⟩,⟨⟨(R u14 Z476 14),Z6148,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u103 Z1798 103),Z3018,(R Z4700 u48 48)⟩,⟨⟨Z989,Z6432,Z989,Z989⟩,(R Z2082 u120 120),(R Z3311 u120 120),(R Z5203 u48 48)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),Z6660,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u113 Z2514 113),Z3620,(R Z5478 u38 38)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R Z5990 u68 68),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1533 93),Z7531,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 Z2789 56),(R Z4336 u38 38)⟩,⟨⟨(R Z776 u75 75),(R Z6214 u74 74),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u108 Z1846 108),Z3049,Z4799⟩,⟨⟨(R u24 Z1006 24),(R Z6518 u92 92),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u108 Z2269 108),Z3355,Z5314⟩,⟨⟨Z1304,Z6696,Z1304,Z1304⟩,(R u49 Z2531 49),Z3774,(R (R Z5554 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5675 u38 38) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1383,(R (R Z6833 u68 68) u92 92),Z1383,Z1383⟩,(R u49 Z2590 49),Z3885⟩,⟨⟨(R Z322 u39 39),(R Z6038 u75 75),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7739,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2893,Z4410⟩,⟨⟨Z921,Z6352,Z921,Z921⟩,(R Z1971 u110 110),(R u108 Z3095 108),Z4846⟩,⟨⟨(R u24 Z1108 24),(R Z6568 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 Z2323 109),Z3488,Z5362⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z5744 u48 48),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1437 u12 12),(R Z6876 u68 68),(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2663,(R Z4022 u42 42)⟩,⟨⟨(R u24 Z365 24),(R Z6098 u64 64),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1756,Z7810,Z1756,Z1756⟩,Z2987,(R Z4536 u48 48)⟩,⟨⟨Z967,(R Z6400 u64 64),Z967,Z967⟩,(R u103 Z2027 103),Z3259,(R (R Z4874 u38 38) u62 62)⟩,⟨⟨(R Z1195 u88 88),Z6610,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u49 Z2494 49),Z3575,(R Z5434 u38 38)⟩⟩,⟨⟨⟨Z148,(R (R Z5868 u48 48) u62 62),Z148,Z148⟩,⟨(R u93 Z1497 93),(R (R Z7376 u64 64) u75 75),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2769,Z4274⟩,⟨⟨Z529,Z6156,Z529,Z529⟩,Z1818,Z3029,(R Z4708 u48 48)⟩,⟨⟨(R u24 Z994 24),Z6444,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u109 Z2122 109),Z3319,Z5225⟩,⟨⟨(R u56 (R u24 Z1217 24) 56),Z6668,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R u113 Z2518 113),Z3637,(R (R Z5501 u48 48) u62 62)⟩⟩,⟨⟨⟨Z283,(R Z5998 u68 68),Z283,Z283⟩,⟨(R u29 Z1556 29),Z7543,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2828,(R Z4362 u62 62)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z6238 u75 75),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R u108 Z1852 108),Z3054,(R Z4804 u38 38)⟩,⟨⟨Z1019,(R (R Z6532 u64 64) u92 92),Z1019,Z1019⟩,(R u108 Z2274 108),Z3375,(R Z5322 u48 48)⟩,⟨⟨Z1322,(R Z6708 u64 64),Z1322,Z1322⟩,(R u113 Z2551 113),Z3823,(R (R Z5579 u48 48) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21137 ok21137)
