import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s20303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (node (lf 125907840344261) (lf 7674737337554715590692) (lf 125907840344261) (lf 125907840344261)) (lf 108807751488355205353373736) (lf 3260741)) (node (node (lf 1155085) (lf 1130533258372415502) (lf 1155085) (lf 1155085)) (lf 8117504253868195217548) (lf 16040943791) (lf 774711497837576227)) (node (node (lf 127005338443943) (lf 1130531062973005892) (lf 127005338443943) (lf 127005338443943)) (lf 14967038151) (lf 134705544077493) (lf 16912449552)) (node (node (lf 1071953480082866342) (lf 1062946278478807052) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1925351) (lf 1153061709118619870) (lf 98967724228660))) (node (node (node (lf 1597575) (lf 138555109113976) (lf 1597575) (lf 1597575)) (node (lf 8486466154191170060422) (lf 1153049059096592422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3359063)) (node (node (lf 44531361898509) (lf 16845766678) (lf 44531361898509) (lf 44531361898509)) (lf 14966907023) (lf 132507192107185) (lf 13087703092)) (node (node (lf 31338833174537) (lf 1130537660848177232) (lf 31338833174537) (lf 31338833174537)) (lf 680011) (lf 140204310421687) (lf 819754099502645288)) (node (node (lf 16308953267) (lf 7674584203072756809742) (lf 16308953267) (lf 16308953267)) (lf 6778560549) (lf 3219847) (lf 963870387895713844))) (node (node (node (lf 13221601413) (lf 137998238859272) (lf 13221601413) (lf 13221601413)) (node (lf 128107132035271) (lf 140753864360052) (lf 128107132035271) (lf 128107132035271)) (lf 110016382146554406048989228) (lf 3260777)) (node (node (lf 1810621) (lf 138000521805862) (lf 1810621) (lf 1810621)) (lf 62128917192777) (lf 9445818464107210014896) (lf 16644333688)) (node (node (lf 11745468587) (lf 140754334695542) (lf 11745468587) (lf 11745468587)) (lf 8389369941) (lf 1693419988264583224) (lf 138549740404776)) (node (node (lf 135252212596902) (lf 114361021104150) (lf 135252212596902) (lf 135252212596902)) (lf 7986864231) (lf 3522833) (lf 13691699276))) (node (node (node (lf 108862792384647) (lf 1130481581190922252) (lf 108862792384647) (lf 108862792384647)) (node (lf 59928551710789) (lf 8560226107782356140102) (lf 59928551710789) (lf 59928551710789)) (lf 8855504637150434525356) (lf 3252619)) (node (node (lf 99517145063557) (lf 138004548419692) (lf 99517145063557) (lf 99517145063557)) (lf 1744981) (lf 68727597867061) (lf 918826688060915728)) (node (node (lf 130303739076749) (lf 108863462883336) (lf 130303739076749) (lf 130303739076749)) (lf 193520556818524) (lf 2072701) (lf 1080956277062631464)) (node (node (lf 16980091053) (lf 1108015258624950294) (lf 16980091053) (lf 16980091053)) (lf 9076870068535266164902) (lf 3211559) (lf 139654621216888)))) (node (node (node (node (lf 286727) (lf 14362083414) (lf 286727) (lf 286727)) (node (lf 8412634141899923931268) (lf 9002947946860493013028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915977) (lf 3211591)) (node (node (lf 11610988677) (lf 137999849668628) (lf 11610988677) (lf 11610988677)) (lf 8707854109071898083468) (lf 17114718383) (lf 918841537642201128)) (node (node (lf 100617059360903) (lf 1130538759554515012) (lf 100617059360903) (lf 100617059360903)) (lf 14430150857) (lf 9150688575524852891828) (lf 1080976068271767568)) (node (node (lf 97318524526761) (lf 738668406630432782) (lf 97318524526761) (lf 97318524526761)) (lf 1925283) (lf 141304359002353) (lf 17047142574))) (node (node (node (lf 1335443) (lf 1080973869248675912) (lf 1335443) (lf 1335443)) (node (lf 40136939708425) (lf 127555160834104) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 3375457)) (node (node (lf 1225023080250834952) (lf 138004279394326) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 999913480043151502) (lf 141303419363505) (lf 13690830883)) (node (node (lf 57728185999397) (lf 1130534363923857512) (lf 57728185999397) (lf 57728185999397)) (lf 1810635) (lf 9372063017957968363734) (lf 1144013272673321000)) (node (node (lf 64325255864357) (lf 936838887815544852) (lf 64325255864357) (lf 64325255864357)) (lf 15638241445) (lf 3416479) (lf 117659824472116))) (node (node (node (lf 1543577607) (lf 137999849668616) (lf 1543577607) (lf 1543577607)) (node (lf 15638012101) (lf 1099005860212703288) (lf 15638012101) (lf 15638012101)) (lf 139104127639757) (lf 3244397)) (node (node (lf 1351843) (lf 1130517866820010022) (lf 1351843) (lf 1351843)) (lf 14027432137) (lf 9445818463007429755056) (lf 16912449603)) (node (node (lf 8633859947400709554314) (lf 96768029392904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810645) (lf 16712130805) (lf 900812290893873192)) (node (node (lf 1405189058262892584) (lf 17180327958) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 7986798631) (lf 3293461) (lf 16107618416))) (node (node (node (lf 9740061023700435124228) (lf 137998104985612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59928551661581) (lf 9076861048134287851600) (lf 59928551661581) (lf 59928551661581)) (lf 201218077835366) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 17181925552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295916741) (lf 139104933028083) (lf 12080021520)) (node (node (lf 8707709976289488486540) (lf 127550328602632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 843877) (lf 1711436585663037532) (lf 98967589650476)) (node (node (lf 614467) (lf 8560036937906308562980) (lf 614467) (lf 614467)) (lf 62129454227529) (lf 3326247) (lf 131954818023496)))) (node (node (node (node (lf 1106053) (lf 17047404630) (lf 1106053) (lf 1106053)) (node (lf 12027664485213765386246) (lf 9076861023945032040484) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 136904835899561) (lf 3342663)) (node (node (lf 1171471) (lf 138002668584980) (lf 1171471) (lf 1171471)) (lf 16040730823) (lf 62129856946257) (lf 139651064332328)) (node (node (lf 8486322024707362447522) (lf 1130533262130511942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 2040023) (lf 140204444672243) (lf 1117024657037197328)) (node (node (lf 97318457409704) (lf 882783596853772302) (lf 97318457409704) (lf 97318457409704)) (lf 1876069) (lf 1157564759124410608) (lf 14362722390))) (node (node (node (lf 1409359877) (lf 9150666036628746534988) (lf 1409359877) (lf 1409359877)) (node (lf 57729796874309) (lf 1044942877501489220) (lf 57729796874309) (lf 57729796874309)) (lf 68726792478765) (lf 3490145)) (node (node (lf 46732801122323) (lf 138005219033110) (lf 46732801122323) (lf 46732801122323)) (lf 1071978770662473870) (lf 132507057856689) (lf 14227767363)) (node (node (lf 128104447402149) (lf 1130534364192292972) (lf 128104447402149) (lf 128104447402149)) (lf 2056415) (lf 9372063017957162926262) (lf 100066833203240)) (node (node (lf 103366241173668) (lf 1108015258624950292) (lf 103366241173668) (lf 103366241173668)) (lf 16443547845) (lf 3211529) (lf 138550545711156))) (node (node (node (lf 2617368583) (lf 138001997414408) (lf 2617368583) (lf 2617368583)) (node (lf 7181279307) (lf 140753998102584) (lf 7181279307) (lf 7181279307)) (lf 132507057823917) (lf 3309935)) (node (node (lf 1351717) (lf 1130537658029604902) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 16443662547) (lf 2080963)) (node (node (lf 164933992292364) (lf 140748494503944) (lf 164933992292364) (lf 164933992292364)) (lf 1826911) (lf 141303956283625) (lf 1144024267789762600)) (node (node (lf 1466539) (lf 1062958370958917654) (lf 1466539) (lf 1466539)) (lf 15638257863) (lf 3293463) (lf 963880283634581576))) (node (node (node (lf 9740205152083120300038) (lf 1130531059214909452) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 100344827939109294114897932) (lf 1153056760107286632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140203907735783) (lf 3391869)) (node (node (lf 8412526040113556504708) (lf 138004279394360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1098999269653364932) (lf 139104933028069) (lf 1490960)) (node (node (lf 97318524510351) (lf 140750642249736) (lf 97318524510351) (lf 97318524510351)) (lf 876611) (lf 9445872513900345131228) (lf 116559775957036)) (node (node (lf 1663171) (lf 1044931881579905060) (lf 1663171) (lf 1663171)) (lf 66528037642281) (lf 3211577) (lf 116561923440716)))) (node (node (node (node (lf 1597573) (lf 2080864) (lf 1597573) (lf 1597573)) (node (lf 15503794375) (lf 1044931881714122790) (lf 15503794375) (lf 15503794375)) (lf 9150666052579048063176) (lf 3211601)) (node (node (lf 11745222795) (lf 138005084798996) (lf 11745222795) (lf 11745222795)) (lf 16040681671) (lf 1657386792662138960) (lf 1425443)) (node (node (lf 1384489) (lf 140754334302278) (lf 1384489) (lf 1384489)) (lf 136353804878024) (lf 140204444672215) (lf 7527046293573482151976)) (node (node (lf 12282405043) (lf 1062927584632946702) (lf 12282405043) (lf 12282405043)) (lf 7047258149) (lf 141304157634800) (lf 16912859260))) (node (node (node (lf 2483200005) (lf 1117024657037197408) (lf 2483200005) (lf 2483200005)) (node (lf 114912455614661) (lf 1107999869354557520) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930605) (lf 3195235)) (node (node (lf 5838659603) (lf 137999715598372) (lf 5838659603) (lf 5838659603)) (lf 44535388905489) (lf 141303419314385) (lf 786499)) (node (node (lf 1044931881915957412) (lf 1130537662861443182) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1126021967398977738) (lf 66528440393785) (lf 116559507521576)) (node (node (lf 1098981675319574692) (lf 891803990382395414) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7449944167) (lf 3162383) (lf 954862083492184116))) (node (node (node (lf 4765048839) (lf 138004682096648) (lf 4765048839) (lf 4765048839)) (node (lf 1925323) (lf 1153035866970128452) (lf 1925323) (lf 1925323)) (lf 139104127590605) (lf 3178869)) (node (node (lf 88255274414891845003001860) (lf 138001864065092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14295916691) (lf 9224480056519836713138) (lf 1135023667417153620)) (node (node (lf 95119232770189) (lf 1044926379994693640) (lf 95119232770189) (lf 95119232770189)) (lf 17114587351) (lf 2072827) (lf 9298077839840896450600)) (node (node (lf 12685058221) (lf 140750776483862) (lf 12685058221) (lf 12685058221)) (lf 16040911015) (lf 3260709) (lf 1135024766056366166))) (node (node (node (lf 11476770955) (lf 137998238924814) (lf 11476770955) (lf 11476770955)) (node (lf 130306155323589) (lf 1153056760912593012) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735727) (lf 3506557)) (node (node (lf 10847144904496058220550) (lf 138005219033144) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 65426780905495) (lf 136905641074869) (lf 14362001424)) (node (node (lf 96218744414351) (lf 140751447654408) (lf 96218744414351) (lf 96218744414351)) (lf 1925349) (lf 9335178535360133824700) (lf 136350985551916)) (node (node (lf 46734412128261) (lf 1044925280483213348) (lf 46734412128261) (lf 46734412128261)) (lf 108807751488355205487820840) (lf 3547567) (lf 136353133035596))))) (node (node (node (node (node (lf 90117) (lf 136353669906516) (lf 90117) (lf 90117)) (node (lf 125908377247941) (lf 8560226089090658467876) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803303) (lf 3293509)) (node (node (lf 42334217707533) (lf 140754333843470) (lf 42334217707533) (lf 42334217707533)) (lf 8707800064226900869260) (lf 17114718439) (lf 11275624488)) (node (node (lf 100616656707719) (lf 1130533261996294212) (lf 100616656707719) (lf 100616656707719)) (lf 16577650887) (lf 9298276040563618513108) (lf 2080784)) (node (node (lf 1071953480082866318) (lf 9003074034455920082956) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1990887) (lf 1153061709118554334) (lf 1491118))) (node (node (node (lf 1204363) (lf 17047683192) (lf 1204363) (lf 1204363)) (node (lf 1646665) (lf 9076861025044543668262) (lf 1646665) (lf 1646665)) (lf 9150666052578913616040) (lf 3359067)) (node (node (lf 44531361898505) (lf 16844783638) (lf 44531361898505) (lf 44531361898505)) (lf 16040648847) (lf 141303419363561) (lf 1491107)) (node (node (lf 57728185999399) (lf 1130538760359821392) (lf 57728185999399) (lf 57728185999399)) (lf 1558297154291384394) (lf 140204310323415) (lf 98967321215016)) (node (node (lf 16308920467) (lf 140749300678670) (lf 16308920467) (lf 16308920467)) (lf 15906709733) (lf 3293443) (lf 1116992775226589236))) (node (node (node (lf 13221798021) (lf 16844488712) (lf 13221798021) (lf 13221798021)) (node (lf 15638012103) (lf 140753998577782) (lf 15638012103) (lf 15638012103)) (lf 139104396091627) (lf 3309929)) (node (node (lf 14765490316) (lf 137999849816102) (lf 14765490316) (lf 14765490316)) (lf 53331750363153) (lf 8892402629997261095088) (lf 16643981379)) (node (node (lf 15772000427) (lf 91262015422472) (lf 15772000427) (lf 15772000427)) (lf 8389369933) (lf 1693419988130267192) (lf 17047027752)) (node (node (lf 16510279858) (lf 17181310998) (lf 16510279858) (lf 16510279858)) (lf 7449927751) (lf 3178773) (lf 14228570196))) (node (node (node (lf 22541129293831) (lf 137998104690700) (lf 22541129293831) (lf 22541129293831)) (node (lf 59928820162629) (lf 1153049061244076102) (lf 59928820162629) (lf 59928820162629)) (lf 9298226494919463764140) (lf 3277175)) (node (node (lf 125906229469349) (lf 138004682637422) (lf 125906229469349) (lf 125906229469349)) (lf 64327135043605) (lf 66528305913909) (lf 139649251344400)) (node (node (lf 6936768500368374268044) (lf 114361021104136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1585320401457348688) (lf 1711436585663037532) (lf 1116985074618466344)) (node (node (lf 2072765) (lf 792724804888477732) (lf 2072765) (lf 2072765)) (lf 1908841) (lf 3227943) (lf 112163608428616)))) (node (node (node (node (lf 548871) (lf 131955757547606) (lf 548871) (lf 548871)) (node (lf 8412670170696942895236) (lf 9076734923155465437220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835915945) (lf 3227975)) (node (node (lf 13758472325) (lf 16844783636) (lf 13758472325) (lf 13758472325)) (lf 14027415751) (lf 9372026984762366017710) (lf 954870334661230632)) (node (node (lf 127005875364007) (lf 140754334285892) (lf 127005875364007) (lf 127005875364007)) (lf 16711868629) (lf 9298276040562678857908) (lf 1117004865827602448)) (node (node (lf 132503030849709) (lf 747675606019391502) (lf 132503030849709) (lf 132503030849709)) (lf 1990851) (lf 141304358969585) (lf 13423198280))) (node (node (node (lf 7158066364012550996100) (lf 1117002666804510792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57729796874311) (lf 134152230699064) (lf 57729796874311) (lf 57729796874311)) (lf 9224444023324234301610) (lf 3408225)) (node (node (lf 1204243) (lf 138004547862550) (lf 1204243) (lf 1204243)) (lf 1071971074081079438) (lf 132507191877809) (lf 13691543628)) (node (node (lf 57727112224777) (lf 1130537662458789992) (lf 57727112224777) (lf 57727112224777)) (lf 2056413) (lf 9372063017957968363702) (lf 900819992307105832)) (node (node (lf 64325255864341) (lf 127555160834068) (lf 64325255864341) (lf 64325255864341)) (lf 16443613413) (lf 3449251) (lf 12080382004))) (node (node (node (lf 2617319431) (lf 16845766664) (lf 2617319431) (lf 2617319431)) (node (lf 15638077641) (lf 140753058463800) (lf 15638077641) (lf 15638077641)) (lf 139104127639725) (lf 3162479)) (node (node (lf 1368227) (lf 1130531060959739942) (lf 1368227) (lf 1368227)) (lf 16174948557) (lf 1990771) (lf 16913031292)) (node (node (lf 1417261) (lf 90163711868936) (lf 1417261) (lf 1417261)) (lf 16980353229) (lf 141303956300009) (lf 8855337967672552390696)) (node (node (lf 1548467) (lf 891820483057057814) (lf 1548467) (lf 1548467)) (lf 6912794663) (lf 3326229) (lf 16644489336))) (node (node (node (lf 9740205138888510980100) (lf 1130511268005314572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100344237589254090412032012) (lf 1153055658985029712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203907735787) (lf 3187075)) (node (node (lf 8412526040113757855906) (lf 138001863180344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16443416787) (lf 136905641320629) (lf 954862082686615568)) (node (node (lf 8707709974640019669132) (lf 134148203675656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 942181) (lf 141304224719085) (lf 12215222316)) (node (node (lf 680003) (lf 1153012775078117412) (lf 680003) (lf 680003)) (lf 66527500738633) (lf 3391789) (lf 136352864600136)))) (node (node (node (node (lf 1138821) (lf 16107044960) (lf 1138821) (lf 1138821)) (node (lf 12027736542807803314182) (lf 1153055656032239652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136905372803273) (lf 3391821)) (node (node (lf 1140973579) (lf 138004279394324) (lf 1140973579) (lf 1140973579)) (lf 14027382927) (lf 62129856913489) (lf 11544059948)) (node (node (lf 8486285992611741450374) (lf 1130534361642156102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1745097) (lf 136905775538391) (lf 1135043453861691408)) (node (node (lf 131953275027628) (lf 891790796242731022) (lf 131953275027628) (lf 131953275027628)) (lf 7315726437) (lf 141304291885304) (lf 1425504))) (node (node (node (lf 2483101701) (lf 1144052857508429900) (lf 2483101701) (lf 2483101701)) (node (lf 44535120437257) (lf 1044943977013116998) (lf 44535120437257) (lf 44535120437257)) (lf 62129722662989) (lf 3514795)) (node (node (lf 46732801122309) (lf 17181925398) (lf 46732801122309) (lf 46732801122309)) (lf 1712209) (lf 141303419347153) (lf 14228676692)) (node (node (lf 128104984289447) (lf 1130537662727225452) (lf 128104984289447) (lf 128104984289447)) (lf 1728715) (lf 9372058511608756486326) (lf 1116992774421282856)) (node (node (lf 1098981675319574692) (lf 140753863868436) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443547813) (lf 3260681) (lf 17047126068))) (node (node (node (lf 4764852231) (lf 138002668584968) (lf 4764852231) (lf 4764852231)) (node (lf 1679563) (lf 7674737355146901635140) (lf 1679563) (lf 1679563)) (lf 139104396091597) (lf 3342703)) (node (node (lf 29140078370853) (lf 1130538757541249062) (lf 29140078370853) (lf 29140078370853)) (lf 5839167571) (lf 16443662515) (lf 918844288233209928)) (node (node (lf 1351139264859242508) (lf 96768163627016) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 6510338135) (lf 17249018101) (lf 7822338313941447966760)) (node (node (lf 2056371) (lf 1071965570347876374) (lf 2056371) (lf 2056371)) (lf 15638257831) (lf 3326231) (lf 1080973873946427464))) (node (node (node (lf 9740205152083120300036) (lf 1130533258238197772) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 114912724082885) (lf 9076870070726705397868) (lf 114912724082885) (lf 114912724082885)) (lf 16175194343) (lf 3416479)) (node (node (lf 1368103) (lf 138004547862584) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 139104933028053) (lf 13422362640)) (node (node (lf 97318524477583) (lf 936857579513495560) (lf 97318524477583) (lf 97318524477583)) (lf 942147) (lf 9445872513900345131196) (lf 117659287601196)) (node (node (lf 1728707) (lf 1098975077108449316) (lf 1728707) (lf 1728707)) (lf 62129453998121) (lf 3277113) (lf 117661435084876)))) (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (node (lf 15503909063) (lf 140749300875302) (lf 15503909063) (lf 15503909063)) (lf 9150666052579048063144) (lf 3244369)) (node (node (lf 11745222791) (lf 138005219033108) (lf 11745222791) (lf 11745222791)) (lf 13624729743) (lf 1657386792527921232) (lf 1425571)) (node (node (lf 31338833174565) (lf 1130531063778312272) (lf 31338833174565) (lf 31338833174565)) (lf 778333) (lf 140204444672183) (lf 11678318632)) (node (node (lf 12148170899) (lf 1071934784021905422) (lf 12148170899) (lf 12148170899)) (lf 7315693637) (lf 3162371) (lf 2080942))) (node (node (node (lf 4630683653) (lf 1135043453861691488) (lf 4630683653) (lf 4630683653)) (node (lf 13490512069) (lf 140751448440912) (lf 13490512069) (lf 13490512069)) (lf 62129722466349) (lf 3342691)) (node (node (lf 1252047976952643590) (lf 1130531060825522212) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 62128917192781) (lf 141303419314353) (lf 1597536)) (node (node (lf 127554691580068) (lf 140754334629998) (lf 127554691580068) (lf 127554691580068)) (lf 6510321749) (lf 66528440295481) (lf 11275075624)) (node (node (lf 134153036538020) (lf 936839987327189014) (lf 134153036538020) (lf 134153036538020)) (lf 7986815079) (lf 3244303) (lf 1116991671688233012))) (node (node (node (lf 11208351879) (lf 138005084798984) (lf 11208351879) (lf 11208351879)) (node (lf 1663115) (lf 1153049061109858372) (lf 1663115) (lf 1663115)) (lf 139104127590573) (lf 3228021)) (node (node (lf 99517413531813) (lf 138001998282822) (lf 99517413531813) (lf 99517413531813)) (lf 16309215443) (lf 2007157) (lf 100066832744464)) (node (node (lf 130303739125901) (lf 140748628738056) (lf 130303739125901) (lf 130303739125901)) (lf 2089183) (lf 2089211) (lf 1144026466813050920)) (node (node (lf 1548469) (lf 1044949469739221014) (lf 1548469) (lf 1548469)) (lf 16577781959) (lf 3309861) (lf 17047142496))) (node (node (node (lf 13624254603) (lf 1130494775464869902) (lf 13624254603) (lf 13624254603)) (lf 114912724033677) (lf 16175194287) (lf 3383707)) (node (node (lf 1324114368157466630) (lf 17181925432) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12618104422856248672326) (lf 139104664461525) (lf 786448)) (node (node (lf 131403384971407) (lf 140753058463752) (lf 131403384971407) (lf 131403384971407)) (lf 1990885) (lf 141304358953199) (lf 138550008840236)) (node (node (lf 97926681079912863791333380) (lf 1098968476816965668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807456308923179341512744) (lf 3178821) (lf 138552156323916))))) (node (node (node (node (node (lf 155653) (lf 138552693194836) (lf 155653) (lf 155653)) (node (lf 8412670172896167502018) (lf 8707800041680603316260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789404873) (lf 3342661)) (node (node (lf 11610988683) (lf 16844505108) (lf 11610988683) (lf 11610988683)) (lf 8707854109071898132620) (lf 140203773452463) (lf 900827139132686376)) (node (node (lf 127005875314855) (lf 1130534361507938372) (lf 127005875314855) (lf 127005875314855)) (lf 135804116164807) (lf 9298276040563618513076) (lf 918844280247222288)) (node (node (lf 1071953480082833550) (lf 9076861010750892507148) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1892515) (lf 1148555360443678942) (lf 109963378016328))) (node (node (node (lf 1335435) (lf 17047715964) (lf 1335435) (lf 1335435)) (node (lf 44535120453701) (lf 107763951239224) (lf 44535120453701) (lf 44535120453701)) (lf 7449976939) (lf 3391835)) (node (node (lf 44531361882121) (lf 138001863180310) (lf 44531361882121) (lf 44531361882121)) (lf 16040845455) (lf 132507192074417) (lf 1597622)) (node (node (lf 57727112241161) (lf 140754334384208) (lf 57727112241161) (lf 57727112241161)) (lf 1827037) (lf 140204310323383) (lf 7379508369780556333096)) (node (node (lf 1482805) (lf 9076861011850404134926) (lf 1482805) (lf 1482805)) (lf 16443580645) (lf 3318163) (lf 112162266251316))) (node (node (node (lf 1105927) (lf 16844505096) (lf 1105927) (lf 1105927)) (node (lf 14027399365) (lf 1098987168514752568) (lf 14027399365) (lf 14027399365)) (lf 132507057873101) (lf 3342697)) (node (node (lf 303139) (lf 1130511269750145062) (lf 303139) (lf 303139)) (lf 62128917192721) (lf 9445818464107209818288) (lf 16644595832)) (node (node (lf 11745452171) (lf 108856348950536) (lf 11745452171) (lf 11745452171)) (lf 14832804045) (lf 141303956300021) (lf 7527172394363048755240)) (node (node (lf 16510279846) (lf 108856349229078) (lf 16510279846) (lf 16510279846)) (lf 7449927719) (lf 3195157) (lf 14362787926))) (node (node (node (lf 40133315338247) (lf 1130494775330652172) (lf 40133315338247) (lf 40133315338247)) (node (lf 44535388872717) (lf 9076861042636729712710) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 3342711)) (node (node (lf 99517413499013) (lf 138005085290612) (lf 99517413499013) (lf 99517413499013)) (lf 12544308438262509879364) (lf 68727329169461) (lf 11543085072)) (node (node (lf 8707709976289488486564) (lf 127555160834056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 193520556818512) (lf 208915598835804) (lf 9150666016837537234984)) (node (node (lf 565315) (lf 747687701855387684) (lf 565315) (lf 565315)) (lf 66528037642343) (lf 3260711) (lf 117661166649416)))) (node (node (node (node (lf 286739) (lf 136353804124246) (lf 286739) (lf 286739)) (node (lf 8412670172895966150788) (lf 1153035864822644772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803301) (lf 3260743)) (node (node (lf 13758734477) (lf 138001863180308) (lf 13758734477) (lf 13758734477)) (lf 14027415695) (lf 1974385) (lf 1080971124227833896)) (node (node (lf 127005875298439) (lf 1130517868967493702) (lf 127005875298439) (lf 127005875298439)) (lf 1761493) (lf 2023543) (lf 1117009263874179088)) (node (node (lf 132503030849705) (lf 96766552883214) (lf 132503030849705) (lf 132503030849705)) (lf 1990819) (lf 141304224751857) (lf 13691633740))) (node (node (node (lf 1089541) (lf 9298113888429124780108) (lf 1089541) (lf 1089541)) (node (lf 44535120453641) (lf 17181311032) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 3440993)) (node (node (lf 1543675923) (lf 138004682096662) (lf 1543675923) (lf 1543675923)) (lf 1071978771065159822) (lf 141303419347177) (lf 13690830915)) (node (node (lf 57728185999369) (lf 1130538761970434152) (lf 57728185999369) (lf 57728185999369)) (lf 1827027) (lf 9372063017957968232630) (lf 954863187835650088)) (node (node (lf 64324987297813) (lf 1044949469739221012) (lf 64324987297813) (lf 64324987297813)) (lf 15906676933) (lf 3482023) (lf 131953475846196))) (node (node (node (lf 4764803079) (lf 16844783624) (lf 4764803079) (lf 4764803079)) (node (lf 1044949476249747652) (lf 1108015258624950328) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104396091621) (lf 3211631)) (node (node (lf 1400995) (lf 1130533259983028262) (lf 1400995) (lf 1400995)) (lf 16174948553) (lf 7986913395) (lf 2080931)) (node (node (lf 59926403915789) (lf 936838887815544840) (lf 59926403915789) (lf 59926403915789)) (lf 1810637) (lf 17249018103) (lf 9150485872852442087464)) (node (node (lf 1548459) (lf 936857579513495574) (lf 1548459) (lf 1548459)) (lf 16040927463) (lf 3162391) (lf 16912924796))) (node (node (node (lf 79791760605864921497911300) (lf 1130512367516958732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100344827885064449117683724) (lf 9076861061328427384936) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175194347) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 138001997414456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832804037) (lf 139104664576213) (lf 1116991671687872528)) (node (node (lf 8707709976289488437388) (lf 17180327944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 876647) (lf 141304224719069) (lf 109962706092076)) (node (node (lf 1614019) (lf 96768029556772) (lf 1614019) (lf 1614019)) (lf 57731139051561) (lf 3457325) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 16643981408) (lf 1204357) (lf 1204357)) (node (lf 98531217821732469624815622) (lf 96768163774502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136905372803241) (lf 3457357)) (node (node (lf 1140973575) (lf 138004547862548) (lf 1140973575) (lf 1140973575)) (lf 14966988943) (lf 62129722695761) (lf 13087637548)) (node (node (lf 8486322021408760414342) (lf 1130537660177088582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 2040021) (lf 136905775538359) (lf 94569274638376)) (node (node (lf 131953275027624) (lf 936826793187524622) (lf 131953275027624) (lf 131953275027624)) (lf 7852597349) (lf 141304291885296) (lf 16107552880))) (node (node (node (lf 4630585349) (lf 1117009263874277460) (lf 4630585349) (lf 4630585349)) (node (lf 57729259970569) (lf 140750777352262) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662957) (lf 3539297)) (node (node (lf 1243022085866012676) (lf 1130494776941264932) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 53331750395977) (lf 141303419347121) (lf 14362001475)) (node (node (lf 128104984289445) (lf 1130538762238869612) (lf 128104984289445) (lf 128104984289445)) (lf 2056403) (lf 2039929) (lf 139650191917096)) (node (node (lf 134153036538034) (lf 891802890870751254) (lf 134153036538034) (lf 134153036538034)) (lf 15369543845) (lf 3293449) (lf 7896107282434980642868))) (node (node (node (lf 2617434119) (lf 138004279394312) (lf 2617434119) (lf 2617434119)) (node (lf 15772262603) (lf 1153030369411907652) (lf 15772262603) (lf 15772262603)) (lf 139104396091565) (lf 3457393)) (node (node (lf 55528894341157) (lf 140754334040102) (lf 55528894341157) (lf 55528894341157)) (lf 14430150867) (lf 16577880275) (lf 1080976073842098252)) (node (node (lf 97318390292645) (lf 91263223513096) (lf 97318390292645) (lf 97318390292645)) (lf 794719) (lf 16712114409) (lf 8855355982071061905448)) (node (node (lf 2056363) (lf 1098987168514752534) (lf 2056363) (lf 2056363)) (lf 16577847527) (lf 3178789) (lf 1117002670965456968))) (node (node (node (lf 1006739467) (lf 1130537656284774412) (lf 1006739467) (lf 1006739467)) (node (lf 114912724082829) (lf 9076897092324469669996) (lf 114912724082829) (lf 114912724082829)) (lf 132507192058031) (lf 3441021)) (node (node (lf 1324080283297005574) (lf 138004682096696) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 65426781003799) (lf 139104933028021) (lf 13690830864)) (node (node (lf 131403519221927) (lf 140750776483848) (lf 131403519221927) (lf 131403519221927)) (lf 106994141370981130044981282) (lf 9445872513900345000124) (lf 11543511084)) (node (node (lf 1613893) (lf 140749300858916) (lf 1613893) (lf 1613893)) (lf 66527500509225) (lf 3309881) (lf 13690994764)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (node (lf 14430036103) (lf 1044926379994841126) (lf 14430036103) (lf 14430036103)) (lf 8855486620552901755048) (lf 3391829)) (node (node (lf 95667109314694) (lf 17181925396) (lf 95667109314694) (lf 95667109314694)) (lf 16040681615) (lf 132507192107241) (lf 1425475)) (node (node (lf 22542605918217) (lf 1130533262801600592) (lf 22542605918217) (lf 22542605918217)) (lf 761931) (lf 136905775440055) (lf 900815594260594728)) (node (node (lf 16308936883) (lf 1098956382188781582) (lf 16308936883) (lf 16308936883)) (lf 7852564549) (lf 3187075) (lf 1117024660661141616))) (node (node (node (lf 4630814725) (lf 139654889177184) (lf 4630814725) (lf 4630814725)) (node (lf 128106595147973) (lf 140753059053672) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005) (lf 3178857)) (node (node (lf 1548429) (lf 1130537657895387172) (lf 1548429) (lf 1548429)) (lf 53331750395921) (lf 132506789224625) (lf 16107462768)) (node (node (lf 127555161366694) (lf 1130538762775740532) (lf 127555161366694) (lf 127555161366694)) (lf 6510321741) (lf 66528306077753) (lf 131952670539816)) (node (node (lf 135801968418983) (lf 107763951239190) (lf 135801968418983) (lf 135801968418983)) (lf 7047274567) (lf 3408145) (lf 1135006070466150452))) (node (node (node (lf 13355835527) (lf 138005219033096) (lf 13355835527) (lf 13355835527)) (node (lf 1679437) (lf 9076861041537218084932) (lf 1679437) (lf 1679437)) (lf 9298240007368016167116) (lf 3342709)) (node (node (lf 95119098552453) (lf 138002669371472) (lf 95119098552453) (lf 95119098552453)) (lf 14430134419) (lf 68727329415221) (lf 11274616848)) (node (node (lf 97318390243469) (lf 11811618824) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401457348688) (lf 2056435) (lf 8855392010868080934952)) (node (node (lf 16980091061) (lf 140751447654422) (lf 16980091061) (lf 16980091061)) (lf 16577781927) (lf 3326245) (lf 1117024661198012528))) (node (node (node (lf 11476787339) (lf 138000521609230) (lf 11476787339) (lf 11476787339)) (lf 130305886822541) (lf 17114718443) (lf 1335312)) (node (node (lf 100617059377319) (lf 1130512371275055172) (lf 100617059377319) (lf 100617059377319)) (lf 14430134471) (lf 139104664461493) (lf 16107044880)) (node (node (lf 131403384938639) (lf 1108015258624950280) (lf 131403384938639) (lf 131403384938639)) (lf 1876163) (lf 9445881521099734106334) (lf 17047060524)) (node (node (lf 97926681115941660810297348) (lf 140748494667812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108807751456828358694338600) (lf 3195205) (lf 17047322700))))) (node (node (node (node (node (lf 155655) (lf 17047388244) (lf 155655) (lf 155655)) (node (lf 7822338331541218279556) (lf 8781587017975575740452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132506789404841) (lf 3162439)) (node (node (lf 13758472331) (lf 137999715434516) (lf 13758472331) (lf 13758472331)) (lf 8707854107422429315212) (lf 16040911023) (lf 918826688060915747)) (node (node (lf 127004935774343) (lf 1130537660042870852) (lf 127004935774343) (lf 127004935774343)) (lf 1108007568553951430) (lf 9298276040563618382004) (lf 1080973869248479248)) (node (node (lf 1071952929991475342) (lf 1153055654421626892) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1990891) (lf 141304359002361) (lf 117659959410774))) (node (node (node (lf 1597579) (lf 8855355999663247949896) (lf 1597579) (lf 1597579)) (node (lf 57729259987013) (lf 114361021104184) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235) (lf 3318163)) (node (node (lf 1225023080250851340) (lf 138001997414422) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1071978771065159878) (lf 141303419363537) (lf 17047249078)) (node (node (lf 31338833158153) (lf 1130533264412213352) (lf 31338833158153) (lf 31338833158153)) (lf 1810643) (lf 140204310192311) (lf 7822230227550390878248)) (node (node (lf 31339638464533) (lf 114354578178068) (lf 31339638464533) (lf 31339638464533)) (lf 15638241477) (lf 3350935) (lf 116560312827956))) (node (node (node (lf 1006706695) (lf 137999715434504) (lf 1006706695) (lf 1006706695)) (node (lf 128107132035269) (lf 140750776483896) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873069) (lf 3178861)) (node (node (lf 319523) (lf 1130512369261789222) (lf 319523) (lf 319523)) (lf 12396716465226405969936) (lf 9445818464106941382832) (lf 16912769148)) (node (node (lf 15772016811) (lf 747687700647411720) (lf 15772016811) (lf 15772016811)) (lf 16980353237) (lf 136905775554793) (lf 7822320299542938452008)) (node (node (lf 66524279119913) (lf 114354578456598) (lf 66524279119913) (lf 66524279119913)) (lf 7986798663) (lf 3277077) (lf 1491040))) (node (node (node (lf 40134926016521) (lf 138000521592844) (lf 40134926016521) (lf 40134926016521)) (node (lf 59928820162573) (lf 1153049061915164752) (lf 59928820162573) (lf 59928820162573)) (lf 1648379043718709350) (lf 3424633)) (node (node (lf 125906229502117) (lf 138005219508342) (lf 125906229502117) (lf 125906229502117)) (lf 12544308438262509879316) (lf 112434528969722038816768052) (lf 1425424)) (node (node (lf 8707655931444491223180) (lf 17181310984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 193520556802128) (lf 208915598770268) (lf 11678351404)) (node (node (lf 581699) (lf 7674593222366639472676) (lf 581699) (lf 581699)) (lf 66528037642341) (lf 3309863) (lf 13422559304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138552827412566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1630279) (lf 1153049058962374692) (lf 1630279) (lf 1630279)) (lf 132506789388457) (lf 3293511)) (node (node (lf 918828891447050372) (lf 138001997414420) (lf 918828891447050372) (lf 918828891447050372)) (lf 14966988999) (lf 62129856946281) (lf 1116999921246863400)) (node (node (lf 6715398561535624495238) (lf 1130531063107223622) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1761481) (lf 13798705064518622167126) (lf 1135023662652096528)) (node (node (lf 132503030833321) (lf 78069083848718) (lf 132503030833321) (lf 132503030833321)) (lf 8929278100447367282850) (lf 1157564759124410608) (lf 14228504660))) (node (node (node (lf 872488965) (lf 1144030867275546700) (lf 872488965) (lf 872488965)) (node (lf 57729259986953) (lf 891820490170613828) (lf 57729259986953) (lf 57729259986953)) (lf 68726792478797) (lf 3473761)) (node (node (lf 14094319763) (lf 138005084798998) (lf 14094319763) (lf 14094319763)) (lf 1071978771065127054) (lf 132507057856721) (lf 13691805772)) (node (node (lf 97318121824421) (lf 140754334580840) (lf 97318121824421) (lf 97318121824421)) (lf 1827019) (lf 9150697582724241866934) (lf 963870387090407464)) (node (node (lf 134702322573477) (lf 140751447654420) (lf 134702322573477) (lf 134702322573477)) (lf 15906676901) (lf 3178761) (lf 136351522422836))) (node (node (node (lf 1543626759) (lf 138001863180296) (lf 1543626759) (lf 1543626759)) (node (lf 1663051) (lf 140753863868472) (lf 1663051) (lf 1663051)) (lf 132507057823949) (lf 3285391)) (node (node (lf 1466531) (lf 1130534359494672422) (lf 1466531) (lf 1466531)) (lf 131955422757064) (lf 16577896691) (lf 2080835)) (node (node (lf 164929764360204) (lf 1044925280483049480) (lf 164929764360204) (lf 164929764360204)) (lf 2072797) (lf 16712130793) (lf 9298059825442386935848)) (node (node (lf 2056381) (lf 1044943972181000214) (lf 2056381) (lf 2056381)) (lf 16577798375) (lf 3277079) (lf 2080950))) (node (node (node (lf 9740205152082650513412) (lf 1130517865075179532) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100344827939109294114947084) (lf 1153055660595642472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192090799) (lf 3375485)) (node (node (lf 8412526037914533249156) (lf 138002668585016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443416773) (lf 139104664576181) (lf 1135006070465789968)) (node (node (lf 97318524510375) (lf 936856480001851400) (lf 97318524510375) (lf 97318524510375)) (lf 843811) (lf 141304224653533) (lf 112161729380396)) (node (node (lf 1630403) (lf 936845490522816548) (lf 1630403) (lf 1630403)) (lf 66528037642313) (lf 3178809) (lf 17047289928)))) (node (node (node (node (lf 1335429) (lf 16912449632) (lf 1335429) (lf 1335429)) (node (lf 14430052551) (lf 936845490657034278) (lf 14430052551) (lf 14430052551)) (lf 132506789159081) (lf 3178833)) (node (node (lf 1215980696489771014) (lf 138004682096660) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 16040730767) (lf 1657386792662171728) (lf 12215238723)) (node (node (lf 8486322024707295297670) (lf 1130538759688732742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 2040009) (lf 140204444672231) (lf 7379472340983537303592)) (node (node (lf 131953275011240) (lf 1044913185855029262) (lf 131953275011240) (lf 131953275011240)) (lf 7047258181) (lf 141304291852528) (lf 16644423800))) (node (node (node (lf 4630618117) (lf 1135023662652194900) (lf 4630618117) (lf 4630618117)) (node (lf 57729796874249) (lf 1044949474571255888) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3162467)) (node (node (lf 10182981059645083369476) (lf 138000521789476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 62127843418185) (lf 132507057660081) (lf 1335392)) (node (node (lf 96768366002340) (lf 140754334613612) (lf 96768366002340) (lf 96768366002340)) (lf 2056395) (lf 66528440393833) (lf 109962437656616)) (node (node (lf 134152566751396) (lf 936838887815544854) (lf 134152566751396) (lf 134152566751396)) (lf 1892455) (lf 3326217) (lf 1144026467618357300))) (node (node (node (lf 4764917767) (lf 138004547862536) (lf 4764917767) (lf 4764917767)) (node (lf 13758980235) (lf 8560226106682844512324) (lf 13758980235) (lf 13758980235)) (lf 132507057627309) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 16845766712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16309199059) (lf 16577880243) (lf 139651668533324)) (node (node (lf 97318390292621) (lf 891803990382395400) (lf 97318390292621) (lf 97318390292621)) (lf 1827031) (lf 17249018089) (lf 9150503887250951602216)) (node (node (lf 137451571396778) (lf 1107994367903711254) (lf 137451571396778) (lf 137451571396778)) (lf 16040911047) (lf 3195173) (lf 139652205297748))) (node (node (node (lf 9597722763) (lf 140754333827084) (lf 9597722763) (lf 9597722763)) (node (lf 121510062301381) (lf 1153056760375722092) (lf 121510062301381) (lf 121510062301381)) (lf 17114734831) (lf 3473789)) (node (node (lf 10847144904496058220550) (lf 138005084799032) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 65427317907479) (lf 136905641205941) (lf 14227767312)) (node (node (lf 131403519221903) (lf 1044949469739221000) (lf 131403519221903) (lf 131403519221903)) (lf 1892581) (lf 9445872513899808129212) (lf 131952938975276)) (node (node (lf 46734412161093) (lf 936838887815708708) (lf 46734412161093) (lf 46734412161093)) (lf 108807751488355205487820872) (lf 3350935) (lf 131955086458956)))) (node (node (node (node (lf 1335431) (lf 17047617648) (lf 1335431) (lf 1335431)) (node (lf 15503777927) (lf 140748628885542) (lf 15503777927) (lf 15503777927)) (lf 9150634525732254580904) (lf 3424597)) (node (node (lf 9346855575561) (lf 137999849668630) (lf 9346855575561) (lf 9346855575561)) (lf 16040845511) (lf 141303419363565) (lf 12080930868)) (node (node (lf 57727112241189) (lf 1130534362313244752) (lf 57727112241189) (lf 57727112241189)) (lf 778315) (lf 140204310421719) (lf 139649655046184)) (node (node (lf 12282388627) (lf 1107963581577740302) (lf 12282388627) (lf 12282388627)) (lf 7852564517) (lf 3195139) (lf 12215287860))) (node (node (node (lf 11074117765) (lf 137998104625160) (lf 11074117765) (lf 11074117765)) (node (lf 14027399367) (lf 1108015262517346412) (lf 14027399367) (lf 14027399367)) (lf 110016824881924623630630988) (lf 3211625)) (node (node (lf 1810573) (lf 140754334023716) (lf 1810573) (lf 1810573)) (lf 62127843418129) (lf 141303419117745) (lf 16107044931)) (node (node (lf 127555161366692) (lf 140754334679156) (lf 127555161366692) (lf 127555161366692)) (lf 8389402717) (lf 1693419988264583272) (lf 136350717116456)) (node (node (lf 12282380454) (lf 108863462883350) (lf 12282380454) (lf 12282380454)) (lf 7047274535) (lf 3457297) (lf 13423263816))) (node (node (node (lf 13356032135) (lf 17181925384) (lf 13356032135) (lf 13356032135)) (node (lf 44535388921925) (lf 1153055658179723332) (lf 44535388921925) (lf 44535388921925)) (lf 9298240007368016167084) (lf 3211639)) (node (node (lf 125905692598437) (lf 138004279984232) (lf 125905692598437) (lf 125905692598437)) (lf 8929188018558074372242) (lf 68727597867093) (lf 900812289282998288)) (node (node (lf 130304007577765) (lf 107763951239176) (lf 130304007577765) (lf 130304007577765)) (lf 1585320401457348688) (lf 2056427) (lf 9298113868637915480104)) (node (node (lf 1548461) (lf 140753058463766) (lf 1548461) (lf 1548461)) (lf 15503777959) (lf 3162407) (lf 139654084345968))) (node (node (node (lf 909820592747806859) (lf 1130531059349127182) (lf 909820592747806859) (lf 909820592747806859)) (lf 8707854109071898132676) (lf 140203773485231) (lf 548880)) (node (node (lf 96218610196615) (lf 1130517868833275972) (lf 96218610196615) (lf 96218610196615)) (lf 16577650899) (lf 139104664330421) (lf 16643981328)) (node (node (lf 792729753094504590) (lf 140753863868424) (lf 792729753094504590) (lf 792729753094504590)) (lf 1876131) (lf 1153061709118619886) (lf 12081020980)) (node (node (lf 117111747322053) (lf 7674728330355460833316) (lf 117111747322053) (lf 117111747322053)) (lf 108807751488355205487591464) (lf 3227973) (lf 117661971955796))))))
set_option maxRecDepth 524288 in
private def p20303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c33586610b5e16ec04b800300d52bfe063804b00e70f2407c407180e200040394afd83ca00d40fe4afb941206ac4d44af7883612b45064aef94062bdc5774af9828e075a4c6c98d0bf92bde4db804900e22bd62d7866b0b9a0f440f78243044226dc02482f3017602b44d44aef94022bbc5014af3818e0f2c07c4af1959e281a577caed15de282c1e3898895df153c57783c3140e28342bd84a30b2d2bbe4c48aed806226a2575c5b70bee18444cc4ae982ea2b02565cacb0bd12b9e29e81ab0b4a274a572c01100420ec4177820a95c72b4c0374ae18cd616bc0374adf8c4e179a56ec39307f92b6e1fe8ad9932e2b5e2e4863c95ab04cc4f74ad38b6e17dc308899695a306ac05b4acf8af62832108c1e70421132e1dd812d0a1e072426581a50a111836563860d0175001602480bb000a01ba566c03500dd2b2e2fb864507f12b26111823b07fa0e5c4ff460d8b9e1832563c3c705f20852562c9c5009a190c54ec06f1537189c2da4a97874a155420f4039818a00e24edc503033a141a4e9c0c713a52766063812301f2262c1ff49d78cc216ea07bc0c7024203dc4eac6ef00dd274e1df805501f1274606380ad01f202ec2f285cf8c9e173a0ddc0e1036f06ec0e581b6939f017c54e49cd86b611dc2be49cb86560c942c0450b8a3615fa074c0c9007e03a2283c50b06f6141a2f6c6770cae17b24e3c4e109c620124e2c3bd07f927061da80f0937f133c28249bb8bee19124dac0770139269e03b808e8a63156c2ac85928a5b14b41c18530933f0b5c26c4989809a26224cdc01f071d26661e5899783ce084a4cac1e700b208524c9c19903ad263e06583d9071d1bbe53e85ae8dd7263c37784df0dd5263e27084e30e1d263633685b0931729f431e498983ce084c03688798c0e19c633585ae8cd308dc11588508ccf23dc0d388988c3f19a430f45ef8912027415445df871e157426a83388baf0f3420d45a98ce216a431583608b5716ac3334563867e158a0fdc1e503f51726335860689a3157426845a783ca0e5c11881fa89a3134419c4039834e0e6401c80d88b4b07242ef866b0bdd16860a0807d01390c7627d84ed071d09c621e856684db09b418e82708b3f0cec1ae4577869615da13ac55f06b611f42c1414d8ab215d42bb84cf07560e3a08bc5b101af003c2d0859e80f701ec13a808e80cb0e9c1024009875204c420e4007814a01240268047000e27344c98009052e274a004c049000e0134022804b137226fc023899302e62b044e780cb014a27340328081001214d44e2853d0a76035c4ea89d913ae12fc2cc859707ba0b3c2b58117051a149c54b82ef0631035e29a8049009a011402589b9008e264c0b98ac1139e14f44ea89d9048a12fc2cc89cb0ac215ac4e88269084a123c54d40098092001c0268045009626e44df8047132605cc56089cf077202944e6800913b212fc0ca40098092001c0268045009626e44df8047132605cc56089cf014a273403180650012000409789b507320ff431f85a10bae035c0a5814d032612dc4e84007814a018c024804b008e01142d389c11376265406583df1582044c4ed812f136e271c1cc89a70012001c00081a701b2176c05a85a50b91169e024804b008e262c2d38049008e0a4c148899a8b4f0f7c0248047008a26342d38ac110f20a4c4c74879931a011406583df0b4e044c0978ac100c60194024804700120004149899713120ee41cc83fd0c7e16842eb80d7029605340c984b71331169e4c683df0092011c02281730b4e14d443c80fd1586263e4cb899f131d2b0e25e82410841267e0f7853b133e08fc4cec303044121e629a83df019604540998997133a263a2d3c98d02e60f7c0318065008a169c07e81ef047e0884188874c8b4f26341ef80cb00c601940248047008a21e408a8133025e265c2d389889583032c1e98133022505e603e817901390dae287836b07f92afe0d081d695730d141424ab1833207022f8ca950be126460d58a088b0b156c2c245f38c9e17ca43cc1ef00920134023804501960f7c5528115132208e4110828b05260a3c5588879031a2ae44dec2fd067126464c889bc957b07b4064804300552aee1a28338957309dc1674ab7876a010c10446038c4e180a4c5c29313152a5633685d6933b14ec29e899f133a133c2eec3030a5d169e1dc83970012000454a83fd0106191406b85a70bb92ad60b781d6932b26540b989ba95670f5c1ef8180955f0a4c557498d8092011c4c68049009a26fa558c9bf131b0a4c4c64aaf8522060a4c8c17313212ab60658116955705040c14aa995320d8a553c55b06b612242c14aa581960f7c08b4a9587722a522e3c5c7016d2a8e32785c69537002c000839b03f62a6c21f46498cc21922550c5590aed2a7e33685fc953b0f7c08a4a9b8c9219842ff46218cf618822f5c6730bd52a661b2862a952f0d2c143457f8ab615fa54ac00b00020e5c0fd83fd152717f4336863e952313842b24a8f87e2034c4f84a8d82820602211c3770a5510862108377084519561ea852a8b5b16b432a4a8b83a2061a544c0cd019e075a543c14102d12a1606d81d902c52a0e0f881f306710b9e16982e69503066453fc14103b2075a53ec66b0bbd18de04080a68b3b167431b837486cf038409d43658ce619c218dc36706360d9253dc259054d) (ReplayFast.packedGroup 6 0x3aa076c0c901d9043e065810e840f07b4103420d83da0832215c55f085515d62ac85748ae715642b945718ab215c2110c1ef04410b7e0f982de8af315642bc420983da0822102c1ed0409182e1ad860a9323016c560498b80be2a924a6c1ed156d0dae13d820882db07440e040f9877e031c1b580f882cf059c0e6816c8e630ca4156472d88f6130a336c48f07ed19961dd836b13a517d61d68af68bd317dc2f445d3824627522e8c2530509172e4c583fa8b6b048c57344cb824614ec039836b93160ff217bcad707f50bd6199830680c7018c4a682f5025a27da17ac94d132227dc4a689a900620dac1118063046a27fc1178a010b6a26dc05682f505e60c0c50583bb0b9602ec2e985d10bee189c33285f50a1e133450483b1141a154c26542f586d6088c031894d045e28044fb89a9046a27fc4db899d03da0f8c11083b707b60f7c50581c513ce04ec33689d113420bd417b83150e621cb419d835f0c3b0b9431586118ce618722dac1ed00c614f429d8a0914162b9418183db04410dae4a680630c2216d41798303141626dc4fb853b13de0eec1b541fd83ca07f22dac5b5132225322dac9f70b6a2c4c4a645b5929a16d44c8c049136d191606380f88b6b16d431385e70b6e17dc322861103de018c4db8a0513aa279c02f83df1322088450583bb1591275606383bf01f1264630883db136e28142da86270bea16dc2fb864503de018c02f822115920ee450381c91322275457d4a058b6a189c2f385b70bee19140f780630a6a14f429d8a09141628341ed8ad1140e274c1dc89e700be088411d89ff072e0fec246848f160e2812308c61114012b4603185350a7a28244eaca0d099e15ec2944611929a013430885f70b6e2752567c09f00d91846308806314070ef44cb436b8c8a19941b549ef8bee16dc2e98004939f00c403749bb813200aa4d0c9f703de018c4db899d04420f6c1ef8a0b038a14ec399499d80c6017c57289e715ce28224c8c54d141926361de8ad88f6b2a4c4e246398b6e26ec1fd460b891216122e2c98d00dd0f0615083388007000c03442af80aa2742031ca0316020f044f389f7129a012c5018063074a28241578a0b0cda26a2157ca03074628141bd89f70782279c090804b055e0f44181852915e2031c1e2842501f21714234406393ee253415783c113ce048402580c714060f440318223083e106409b848d094a12c45038a05078a109430580f8878318e44a68a03055e017c4fb83d100c6088c0f7822105e6267450589b7009227bc577813315d22c142108a97140e27fc2588a0903ca28142668539001b0f04006466d835614e42d245bb84a60ce2157c6390b750aae155832f055d18e65808a028b4b04842d280728b7319ac2dc45bb8b762532305c4670b8b17a42fb86528b77280431c89e7136e280c031822913fe27dc0908aed0796016457985e10cda17142dd89a913a202b417982f914160f3c3058991016919762f484e70bee197232fc35b150518e650183d300c6088c4f78133083e0e9c4ff822912990036212850f0cbe199433685f70c72174c1ba800d0175172e17785bb1412172c26685390bee199428745bb85c20bbc4d48a09015a2b42031ca0300c616ec02f89e7129a01144fb87b502422bb42a7806f141616d456f80728f6b279c4fb89ef0f6a0f241e28a0b140e12941e88243060610641bd8acf0a511ed609080c7134203e22ddc0630b76280a306c4cf0a5118061b489968b8f16dc2fb8611042116ee4a68a01136e16ec4fb804515da092418b830f062627fc3da8aed03ce01141e989a9015a171c50582f90c19171e4d489f7139e182c3008a090c9e06ac17185c6939f26a43058a09073a0b8c0fe460b874a133c28485030a5e06640ee81b08b7726dc4a68a010c1627dc0228aed0b761ed64f3812115c116ee4fb83d3152e28244f789a9036e06ac2dd854f0622282c17c87b48c1704644a6804515da01bc2da86270bce2bcc56a406380c625322fec0cb139d082e0f6820a8b9b17f433680590c15084e33585cc80c7280c031821295df0f441c8813315de2c1457a4af783da010458a4af5940a0e6c4ff4aeb84a60ab2031cb0100c501ce063807293ab013458949a195da2752328c4250881018e4d08b031342018c08c89ef0ca2090c2dd465195d2281c1e98a0115ee2c3c1e1865114092686575804b008e26844f345bb8b761082575caed15d62bd450049a193de2b044d04af595ea01ba560c17315812bae5768aea9637079c5638af3162f2b7c3074aeb95d6282c0268607162d194630784250c4e19442344b19809a01ba58bc3c7132d2c5613e820895d72bac58a4b1186ae0ce2575cb1113ce012c5758b1295c32664303cae10c0d2c465888b15940226760f783cf04862672588c04d16222c4e576806e962301342db85f70c2227bc587cae9140e19c61e189968c9719c43254b0d8a220e3a585c4d303ad2bbe09984b1083506f60de81d695ab2b544f342139406084c5774b098cda18e41ba4b078ad6166257bc3a302322bda08ac0cb0229084e5808212960b0f4411e83a7083d084e1098119048610842dd89ee9607279c09089f68007000c04b4b018aae2832109c21313ed182e30489988b7712ec5064213940201340f381190242279c4f780cb07a6044c5748173140e26841e182130c0e)) (q (ReplayFast.packedGroup 6 0x29cc1dc839e8007000c51f439f90f22b8a1b5c04106d50c2e14d83c0848306a412040f380d225f2001c87914e6000c4c280f3026a04cc5088a4d14460f144d881a715e625f401785c3016a02b44f04247874207ea120c39f01b103ce0798a76847b08a44cb40f381e62844120822312fa000c4c2802f0bb221e453980a500da16c454f8247047a2972123c3a1139903ce4be8003130a00bc43c867101e60edc1e88a650bb22b8c4be40f3875203cc53484bd083a03cc120ca690ce225f40018985005e176443c8a73048229941e18ae281e703cc52e897d0006261443c82b3061503ce33883a90006261443c8a7312fa03cc1238a69014a1b7c11ec23d14ca0f0c4c44247897a091c20e40f38ce2000c4c2887912fa0edc1e883d314ca288c4c48a69048e03ca4c4c02f014a2622338c22314ed18ee12a842a86170a0c05282650dc1000e4be863b000600b40198aef1421000e52680030c7612f42ec887914e625f43388a23078a275c2d7806f0446178c53283d1083a0ea41858a1093af29cc1e285d910f229f43224671949a000c31d84bd0bb221e4539897d07a626444d289d700de16bc2d985c90be619c453282411586002420e853514220e940e481a914e9275e1e982230842002420e853514220e441d28a75035203642f8c5f1039117664be804b008e288c4c889a4816f176405b463b94e604cc51183c512fa012c09a8a11149a000c25e8879061719144be80330bc2179c54a8a9b00de088c18545e392fa2b24114804114b90c2e167827b14ba0e8457689b0800721e4539897d14d2000c09a8133142229345118033078a0c2c111823314ba01041d3820b13620b844f080ad034e2b9c05b8aa30bc90c2e53980030266288c1e2897d009604d4508803310f22bda001ca6912fa000c5118991134a028c185897d1322269402383d310f229cc2f18a5d006a01b42d785c90ce229941218a768bc701041d3824904160c5420f430b92fa088c119822d14ba299402083a704162c1402f830a800721e4539897d00960f1431d89a5014619142f185e713ae2a6c001463b94e60f144be804b10f218ec0798ac714ca08f452e803515ef01bc2d78af394fa2b9c4f04ac790f219ca079c0f3038a1caa31dc97d044608cc1168a5d14ca01041d3820b16060174185c30b0c752af61d38a5c8ddf0f1402580a300da1bbc3224a778a8e29da43cc97d10f22b1c5368abd15e6261401f8af6957b004400a801312fa28fc55e8a5d04662c0425e8a68957b25f455e8af69603088c08c897d045229941e8841d149a0ea40938a1095e728fc5638a6d005a25f45798b0095eb0a4c4d24af392fa264458a4ac7961e25f243cca7312fa2bcc4c2887916262bd45088223023225f449a8a4d024228fc5118ac70012017c25e8a65045a29a257acaf512f92c0e4be8b05158629741198a6890f325f4017887914ca2c0c58ac9a5008e027c03585af0b7225f404f8075008e025a581c97d162a2c0c5364b1580ba04644be8125144628fc0b98b0787be044a43cc97d10f226945838b1394da2c3e0968a4c960f25f4581ca3f13222c065118afb8242293243cc02f013e21e2579c97d15e62bde5088af5824e2932564c97d044608b41148ac890f3011c43c4af3949a2bc608c897d025a28fc5368aef82ba2b5243cc67110f201aa576c03b034e0362573c0550c892b7e1d980ee95b706640e14ad5875203b2568c2d516212b265348a5d074e0daa563c3d30752045408980ef150203b2562c3b501dd2b061da80ec956f057407645d995461762552c27b059d26de111823b047e297453484930cf50a261df81250c890a0e141832905111ed61cb87b50cd505f60be83d91559195e0be86568c3326dc3354601806e0994300461786c2166c3154601858e186430b8a9f0b921802506c1990361282e1ee81129413143c3118640933f06844cf4a07828e0e3a502c32d06660ab2500c3bd072e2b6a4ffc42913ef01e40a449ef84c6169a4f3c25304fd27661c9849507ed174e02a85d28ccb0e5c33240d78172035a17bc99709260bda4eac393092a0fea4e8c3950a7a0ff2335c0370cd518361ce81fc8a8f155c4e84401879e151c30643ff88020da41ff46338a7618ca4e8c4bb0841095e12b807e939b09940fd46018c0207ea4e0c55505e126de549867a933319ec1cb803b0c7e2a7c0fe467b872e0fea339c999162e26a2335c2650b4d1046208854f0aaa13641c74663865a0ccc154466182ea195e1ec81128c9f0f7c110463b87a20882319c3bf13b103de02580f68c6308bc56244cb877e132a2d2c04b0b49189e2af833886d707b41b5462580b22c6a2fcc1e7158d036606280d881f7031c07d40f5818e03d210ac1e7042917062fc85c08bef18cc31845b78bee16da2d1c6270b45183e313860e8c2b195c30a45bf8cae16fa2cdc6730b35184e3398612864719ec19146238c9e198a30dc6610c35003e335800e86eb18ec1ba43238c460c8a2cdc6250645003e2cd800e8b47168c007467180a619c24d4c05915e5268606489c0933f15744cf499d8ab627324ccc059133115de2ac8576807304a401c406583da0192004c3d3001105e602d817889b3157426c4149819a05222bec55b0af916062ad85808b07156c2c141138196044a088c0cb022103c606480f081df032407740eb8192) (q (ReplayFast.packedGroup 6 0xaa255ec31300e12a961c9812507f52a8e1fb8a930cd529de02f8b06870f0e1c2314007805e001a122c427131d08261d6824504f20822369c24d0da529d6093806e94e70e042314a6d84d208d40fd4a698606070a532c1ef0561113e07e813c888b1114227838e885316342144a618b1a078c1a789a5154213a452c4a5d83da07c413f4a59889a110c1c74a5789de13f41c74a4d87060ddc2844a41831a03f40df813d03a2128c0c04a3f84a6288c13f46358636029c2e0c5c10c69019e03380a894470ec41058a118116030a4dbc18d136d278604882b093af0d5c17a82b0939b0b2c575497794ae25dc1148a60937b08cc118897a937329644b8823714b526de07e81849363040c0e249a583c615d24c8c34f085126261d980f0930b03fc09b497d820604da4abc357043a0ac228cc58b0a3226724a2c5190c1509c619e8aa904e1250e07e81c4926b134416f487988f2160a33bc527038519c62838a4082db03f40b681808caf0f8c29f4639876603b230fc33f1521183616e80ae8be317f4155407f84b601fa2f1c3af01d902de1d580b708c10d0e1a185668bb3135416f40eb875e03aa2dcc51b0b0116ce1d983af0af115a621e83430ad110a60f18aa0883b0d0c13843c18b1611e428543a188a2111c1c7439f89ca1592191c1990369097e191861f04be0b921bcc19f05b202ba1b7c11d14310c061f8849a85db016c01542e988aa2a82151c3d50a510a3e268850884ef0d9454842738682084626f8564840f0ecc07541138cee185413740d781ae044c02c80571285044e06b895700aa251206bc049009601344dc4047848206a42f8400392fa0e840018047054629944be829714d208b451f8207008e2644511811301ae000c4be82a315c22992089c003008e044c4be4207808e000c4be8207022701340894207808e000c089897d074225f4536822f077a2b4c103417d80b605f2103c0d700de25f2003c00700dd044e1518a6481eb0b8c30640d7808e000c08c80f301ae288a079c05b0cad035e57d897c816f0e1c284406b807e03b2023c9b112fa29340358a23024200c44d2804701ea29a410380b714da03cc034806f013e08d44c280d714b903ce0358a23016e29b44be89a5008e044a05bc0f514d226c44be8a4d00d6288c0908031134a02dc2d78a7d042102de4be8047000603cc037809f130a178c05b421180d6288c4be8121134a011c0018645079602da103c003095628fa07ac97d136200c40358a23149a04844d28047014601a42d78a7d01e9044e2d78a7d0511035e1228aa4812f0ed413b406b80d628fa038c3b500860832035c003134a25f4038806b094a2c4a03ac429029101ae001817507b20464089805f002225f45898a6503ce278408c897d008e081c526812714222bc44c2802f00ea027c03585b10b5e17244cb821106de035a038c00307b2269404b8a6d15d204cc252805f14ca081c03885b1152a0a3c13983170bad09ce4be839107520e941398a10851f000c1ec8133094a25f4004841d14220e441d2827380660f0406c420792fa088c1148abd0839025e00189a512fa025c0388237045e29a405bc29114c901c64be804700e2261405b8a11006601ba05bc97d025e057401f80ed076a2b3452e4097800605d41ec897d134a011c2d785c9016e28440978096816f16c454a8a4d007226c2055c38706f2142204bc11300be29941178a028007000c4f04071805e011c5674007800e01c2001c20712fa02ac4c2802f10f2012403780b7142225f4024820701562614539800314da0ee443c85b115362a7c321809714d22624139866b14ca0e441ca8a5d14ea010c4db82ef041509de021820a812f16bc2dc897d009202ac4c28277134a01d404f809684ef16bc2e4820714e6000c53683b90526265c53240b792fa012410380ab130a29cc0018a6d077221e41cc827314d202dc5328ad310f2081c4be80ab130a0124017806e84e700bc1dc80a5092618e403640b792fa02ac4c280b712fa012410380ab130a00bc43c806d0b5e16e414989a500ea025a103c00314da27841398a110732081a139c97d0446000c536823714d208bc532823514ba24d41da894d008609cc13b820b05d20a3c19c4207815626140018a6d12fa08dc534822f14ca081c0178879009201a44be800314da08d452e822f14ca08dc5348223015626140178879126a16c42d78a9514fa03641cf830105da0f16145827a85db09dc176820507620f064d881ad14e90e7e0018a6d12fa017c338430192fa000c536822f14ca088c327867084f70c044de420792fa02de04f8af48157000c536887912fa02ac1118237045e08d45348a6514ba010413d85d9129a081c1c883b114220b8453a8033136227840d680ad016e0362055c97d015601244f040ab800629b40558a1107320f0443c897d00de16c454a80d9149a069c4d840ab878221e44be80ab134a011c03780ab134a0f1451f40ab807e0e7c53281ef0192017403b802b015626c41e0887912fa0a4c14d8a3f02ba269c1a6827f134206944f0804900de02d455185b2878b25f4023803f000629b42d78a9b14fa190c1e286718512288a2ecc23906d50f16539800314da0ee443c815d025e03b41c883b3149a0ff429e8a7487830e844be439f92fa0e7c1d0c03113610bde1dc82f6873f000c536897d009a) (ReplayFast.packedGroup 6 0x1cc2602c18901fa2a32601c19f03852e8e0688ba298032bc45ffc34b08b213c42b84bfd87a20e3a5abc943144615ec5ab417b833e288a03ac17b00e92fee01f83a901dd2fe60a08bc509122a325fbc12b14952b160218ac497eb0e942824adf82d2059401f8ade97e700fc0d84bf189fe2fac59e4b3588fe2cd2590c2b1042e0b3a0b7c793164205ba5f7c12f030d2f262b58a59033a2c5a590cb270f8d05be5e4816f03ba2c845f487c697db07740da4ac983ba00645644beb82c206da00dc01b0022023a5f4c19900d52cf60ee84ff068e15e24adc2cd080a0864126463983b62cf417842578246256a0b7c7930f8e066431c81db0d761adc5ee8ba90332121c085816f16760e3a0a2c145010e095a4c0c3a9074a06da2f8c5f1030918e640b87c70f262f243ba81db0332121c5938bdd036218e45f184630fea00fc4c04be787ba14ba31cc34d0c712f960ed806b16712f8e0d88bdd01d92be61d7845e89ef066427b84eb0329121e2af8af889031204243838e9677157459d407d807e06da03ac07d00e92f861a681db1421108e26784230a052f7e16e833889a306d45ee84d10a0501ae5ee806b03612c861a78b2097bb06c41d981b497b70ebc0db432186b611dc12982cb15e909ae309861104d60c841724b25869a2bda4acc34b08a615e2123c263048d17b61f7849a8ad315a42f68b2492ab0f742954677833219da08bc11700dd251e4aa8947025225625dbc3cd176d278630985bf04de029c12789e097b305040c4816497ab11f45ea4ba387c604ea1b7cba313e20dbc4b24ba39746049409589e296bf07645ec8b5f03a206bc0b24bd983b2030a556c99b15592e8e4a4811f12a503960ec80e517450f661ec848a97af0d6c2c1858108fa2cca5eac48314ad2f4e1e9841a97a30864155451385b6144c5e7c4eb16992f361d08bcb96920e3a5e4c7931032156c54087c6978f07645b54bc58912182c1ee8b3e92e7089c4b94bc38972128c1554bc19096235c09688de977f140c0d94bbd84a60ac25ddc407071d2ee646b88c10242212a5dbc3cf0b092ed62d089b502d12ece10b8357054d2e7e5cf895a976323ec497812d10bd2ebe1e7852a970f11945c34bad85be0ce25d5ca1f12b6049c4f54ba581122e925d4c199037d2e9e1e98180974b07640428b4703612c6e2a881b688a3114458d4ba38112058a5d0c3570a4e2e622e8c08d069a17425cfc951023e25ea5cec1d103712e6e2938584973311dc2c24b978b1a2692080c18d0202101c09e4b95830e04bc0c14b5f96be075a5c9cac1036d2e462c38aa6971f13d458b451b8a36070a54eca9d01b12e362bc8a57028e2d225c5c2b900cd2e2621d8300970f14342c24b8584b211f4215456d8ada2a0c52b4b838c162cfc5c0c3dd03012dfe07081b096fb156c2ac883c96f711dc5b4457788a615da5bcc3170b252dde0fb826c85db07441764b75855617f40c34b59954e162c23c82cb16b12dce0678b4696e3062c0a0847915e62cfc1ee8a8c96df157c0a181d696db0d5c4e64b6b811a2bea5a5c0e716952da61ad85828a17162c2854b6781b604e2597cb2f161926ee04d89ba96cb066c53f4b63865e2ca25b0c9b50022269a4c0c43d010626025afc1d916bb05640d84b5b8a0606d25acc35b04a60d3418282a696af07440c04b55882e2d4e0c6844e8c73076c58b80c30362022c31c4b5183a207345034a6583e229925a7c1d1039a06d25a6c19d09b12d2e27b81b6969309642154b47833600aa5a2c08101852d0e061816103712cce2928b32967f060459f818289ab0f6c29743058ab6161419c83db09aa0c142974a079512281c0eb4b41807e2b5259fc05b02292cf656081b8967706740eb4b398692030a59bc04104192cd6242838e966714841c74b25887a2c92598c58b154d2cbe28d860a965b0b242e84b2b88f2062c2604b29828610aa55bc03f156d2c9e0cc8a22868710dc1a1451d81c604fa0cac38f0a2a042c0e0416b82ce05ac0a081948a2b145428e838e964b020c0a84b2388da11cc1c74b2183b6030a58fc0db027d2c761ab82ac963707640c580e715d305040b2446f88de11d41c74601844a1802115c55315d101661158058954b0efc55247b584561ed230cc2310c3128061138a00840b0ec4102466d877219b217bc39505ed08f6026823c962f076c0da428980960a22583c189162d2c060ee8b0688530d6c5804247807a091a1cfc34f08510d061a0839e81eb00ec07a45f980ae17e2560c043158126961a789a48c9f017c32749a18086268258bc48502022a3258ac33d05760d8a589c1dd09fe06d2511c0fd037d0816102834d14452c3e1ed830504410bb60cd82ec960706c42568b02928b2514586c599154d2c1e27a8572960707440e580db02c90bb60c0818300ee0bb2580c4830a2e15f257acaf505592bee1a680c295ef0b2c2e84af5936a01741534af388f215fa578c51716192bbe02f823b0606193a576c033073218c2336c3930cd90d161a2825315a12ba62b5858e85ef0eec29b83fc80b3016417b45cb8b96191213cc27908b92b8e0e1898a933700844cd4a9d953a176a570cad913a12b3e1cb81fa847308e45674ad39552159a567c2791299058601f81609593295c0da45e38086178a563c3df0bfa017c534822082c30ebc0b080ec8bc7057c2f14ac38122)))) (q (q (ReplayFast.packedGroup 6 0xe941d481b280270c5c0094157867e0cec4024013859a092420b82190ade05242c98451049a06340098a19136a055c3c142a186761f0a10cc317042e0864150829b049215bc0c684b5082e0b340a4823b03de17444c5836712a517462c981dd03322dfc4a9456f862e0b3412484170ade093426181490b2617444fc456f82920b34124841709860a6c15082170b2607742b7856b14291746070813e84930c5c12481d915f60b344f284510292164c22a857909fa2ca412685d104192ca60a4859308aa0b3429884bb03b21144581cb5f0af128660ee89f90af22cb427e820c84932bec16689e50292092412682cd03da076c2c989f90986064404d8099143109262568afb059a27940ed84510186269c129824904fd2bee4f280129557005c00c8a7383ba276e52b85788027005c00c82cd08a2076c061804112b6093425d84ad00262e344ed4451864a11424f2c31713c928e62a981b694332dcc5f149e583b6279425a821704320a8414d81ef0292285c1a789350af200a452b8b8d0856050c0c84a178292164a4b4c0ed12d113461c384d0942b0e1c0da49e9869609fa1c3c19b13d10dee1bd838693f31134229820c93d3074c0ce8bac93cb085c10c82a105360b340a481db03de279426189e916f20d3c22a8453134e030a4f4c01716f2076c52c834f0ad606745a149e583b607bc20984ad160a24d400a8952936f076c5b981b493270d3413f4969942e2f8a4a9c1db0b2624d41a785790052030c52b8b29184d24d62c9894f069e24d42bc494f8b2614c41a7833892970324065813a8e7f032439f494786ee29ca009c01300220272416c2bd0fc51cfe06581368dc309ec18c43ad875a2cda352c521180d14be2ad899289ab0d4c1b04321864214bc26a811f0256251a297c321025a048c4a344d5929604944f24321864225a408d8127128d0c864fc89e90242253a175c2c3056a1b820dcc3b907f5056e0ad8a15143204b44a9415b82b62594091895c82b704940908a28815f066c057415780b62ea20a4c15702b6162c0a484bf096a0c840dc818b0f0506e60ed8b3908ee0d6c35282ad0556096c175808e82b711dc0dc814902b62aac3c14305810a076c5448a7f02b22e920adc14902ae06e40ed815b097211dc59c84d5060a1cfc03d430588ee162c0a4815703720d6c1a48305056113565f281d103061e0a0adc35b08ee27340ed8b390b160ab4155825b05d6023c555898b02b62d9c06d8b0282b70d6c23b81db16720c3451c84c302b61352175c1db16722fcc18681d109a906e61ad855b02ae0d2454181db167205242c584770a5e0ce40dc82d905960bac60e882d0f050bae4d382eb00f914be0ed8b3906b6156c1a48a830a5e30743c18b65105b2a244dd452f84a6269c5b0830d17e6182c0e8819d170214ba2eec33f067a1fea0dcc35b054e0d6c14d830482af11dc1ad81b9105a12fc156825b06520aac25d89cd0292076c0ab818f031a262c0618367011d055e23b835b037220b425f82ad06520aac532814903b616242c580c3136e055c0ae85dd174a087426ac585167613524dbc2ab0bfa064430589b7030d29fe0ed8a89168e075a51cc3d10486107c54b83a9036d20b623b81b903b616242c5882d0c1626dc0c14a378ece1e64138878c93b72fcc03e89db07560e942614a2787060ddc28145dd8192033c2ee445186520a9a0dcc1b908a2062c4164451837205242c4858b0ab620b45fc8a7f08a2036c50bc9db036d26de0e88c2c92c728e44b18a17146e289c29d85a4905b05243c145dd871a0dfc5df432184a62d641a68321050906e623b835b0b0a05240dc85dd16b21a9604886398de21dac4db87c08bbb12fc0a481db0b12162c23b835b105a2d8461680c3033a0ca415383db0bb906e60ed855b151205240dc81d10336067431c8afb0d4a26ea57dc82d01222bea5b7c2bd0e892bee373878d0ece26de15e80830c6920b61908afa8c7311dc1ad858500260064008809d03022f141ee80e1173a04fa0dcc47706b616140ed85890b1630b20bcc33f067a0cec416414983b611dc1ad855b0332075c54485850a421494619817902922dbc0dc414986b611dc4e681db1672052400d8c3082930d6c2ad83491506076c0cc81d7167201e423b858515120ccc12c8b33029214044db863882f306640bc81be986711dc1ad85850b12162c0cc81db185930c623b835b0b0a14945d082b1055a0b341104c2f86660ac2616c1b5099e2d6e5ee8b5a8373076c59c834902b22a0c0dc8501071d2e762c4858b08ee103c256838f0a0609645ce842a98030d4c17d473f807e04fa39cc73f0e7209cc3a045ed856e17b213ac35b04ea30042c04c2b8756118241bc10903891ef63c98aa7103114161d985048f731ee441b87bc8f7313843dc417982f206f2611cc0f18460e3a614c38f003203c2613c0bf04fe269a612c2cf055528760e3881492d3287408e89689847266c013809c9843116c2788572983f13e40da4c1d8692077c04480c28f73137c3dc4c1b85ba02bc0e983388bbf0f6c2ef4c1985a607dc1724b2186ae2c8458e4c1783be2daa274c1e109d215d260ac1e103ad2eee2078bba9827105409e4c11875e1172607c025003e0272606c35b181211f42c24c0b8896116c599483789c620da604c35b071e2ccc2418584980f06840e04731864a) (ReplayFast.packedGroup 6 0x7b41da838e8dbf0ef41df88c68db3243c480822910a91a561cb8395120d18ee15d843700e117461cb82271389172e1df83fc8a270efc2e5446d887201c2208c35500e110361298aba88172eac090811b12a10f460d381a913650eb60ae8b40870f0f2c4ca436786ce1c1c15a870886cf0b0c15e882686a30b04162870485db067424082ec853b13d414e4305892e0a962d6862e84eb161c13a429f89060d6c153428d889218ea12dc45909f615e2124c513046a08bc517422b896608aa11dc12b15d904460f08c2081a30d3451f407b88161042038c33f15a500a618b882c8027004c01484a9097e1cc425a80d10aa60c5418b8071075a279a038c0d1062e00a42548013097e0c542a9858d00e21cc40bc81db036e030c01f815d011e096c156835106c218ac1b2807b02e228da068c0290952004c25f82ab096a05242c98b3d01a2094c4f48b1d04760c62068c029095205242c984b5002612fc398829d09fa0aac0f78b3d01a215bc0ee80c317e606c4064815d14e6023c12c8079085503461558bd104360c62038c013005212a425f818b031a076c39880c304922fa40e88b7480c30cc4154402980c2129c251849f0292076c01485530a9a0c5418b81b503320674038838708f611cc08881a512c501c6609851d051900a60ed846d08e6129c24f8593069e0a740618aab09fa13bc4cd8029010e29745b982a514e500a6239849f0b2611b41a78aab03b6030c29884a7094600a41ab80d1004a174404740298b260d3c5558b3d063200a403840e185de06d203dc7010dea01d620e86e480c301842a98b17002607440c1869480c301d4009814900c2252c58f813f027a03840ed85930a620d3c061829f00f60aac26181ef07be2f2203dc2cd00f60c64370835705610a7e1868b3d062612cc32782aa80c30d9c25982cd00ea004c0a485930a62076c59e834f0632030c14e8357078a13f42778a65053e0c1c1e8817d01120ca418283dd00c10f461a7829d09fa09240e8856f03060f740ad871e86cf01d400981490e62130c2c981db018615ac5f543278e7e107a03ac013029212e45e182430e62155c25683270b26076c0618075167a0d5c18c432783b212e42568bc3140a18e40be81ef07a20d9c193859286cf10342a5855106cd18e6198833705590c9e25c84a30e620f4425681ef064e2d8c53945d183b2032406781b0853f0cb46174029853e0a6401445a187be0e3a124c1db049115be067856e875b025c0db427d84fa0eb22b7c1d1033a2f2a2b6c2351449144e51882291465111e56b823c86cf2d34194c38f02862f32193c45503b212e425d83d1055a05f4194825901a10bae4b2895f044e2582152c0c903610a760ee8578851b130c396847308da2ab2124c06b018503460ee82488053164c0ee80d1005224d2124c56d0af107ce0118015011d01d64e684b9055a0aac12c825b07a22aac047401383e6004c2548075093e076423d8447176905f606485d081a303442c94155869e15e203ac0750026127c0a4831502a901d600984a908da11cc14e847b094e128c24f814903e6163418b824903b601d45b0817901860c9c195828d027a14740be8c23037a2f3a146c0f302b60bac2b74071849a01c41b3820c83e7004c152846d08e60a7423d849f0292164c0ee8c0f01a3253c1a781f313b5004e068831500250346009828d01a2285a190c331066e0a9a146c01302920a3416584b302aa13e41908294851b004c18a80130292144c14684c3052a164c27f84530641144e0a48013095a0552228c1d103322cfa14ac1db16710a3625a8155967a164a068c4551679004e31c80d1002612fc14a84b3051a0554223c09b00b61b620aac1d90b4205a405f83110aa62852009c63901a2004c22384b5031628e460781d9169605740aa80c31692114428986d98a9a07143c144478c7228e406880db019218e40ec8b6b00262d2c2ab84c3088e058406184510a2606942a689628c73034431c818b0292164c0ec834f018605740d8869583321e0a31cc0d10292164c22a853103b20d3c58145d1819a0592080c33d06761fc2068c01301a212d425f8101070f094c124c5d103b60d3451f81b6820304040488553162e066431c40d1820216340a480d1059605e4159856e81a304042c680130492094c36f84ad085a094c0ed8be1069a030c04080770622154c5f58b17036e04f40e881d3070e034402d8a7f06a21a5419f833b0db11a561b0862b0bd6054c34a46df8986174458d42498202004c36f858d128e076c4a9809b03b60c442a98221064209224b1c96302b60baa4a9cb610186114402e882d86220882371c3af08c51b7e08085570985174604b89928a2707bc1ef864f0a260e3a2b7c35506c618ac1b288250efa10743fe4417809a2802190c07d134d092622880c282e30b0c4164101802605241248a17020205c2057c2dd015d04060ee834f0186269c5b081010032005c0dd856b171905c60a4801302e209262c982cb049105c60b882b3012205242c981dd069e030c040831b0c5e16fc053870282e3004c0488149142e105c25a84bb032205c40b981dd0ab20d3c06181d70af202040d7832105d618d43714417942e07741a780c300d62fa44d38b6103a201f40c08b3f0ad60f4c26142eb85d62dbc36f4367876206da124c1dd069625642298a3e8433)) (q (ReplayFast.packedGroup 6 0x157c19b8331065603240f683b50bbe23b44c686e107aa23d419880c903da0cac2af8337076a177c4768043109a04d4478809f077e04642ae855900b223dc0e480db02be1414479853515b901661df839500b20fec477848f041223ca0e4c9a1039e15640e9854905de30b204fc235045e23ac47683db0dc100be002884d1186012c451813d026a23c408c81cf03a6274c2f38a9b005e027c111823511d626840c7c0e1012d027e4e7888a805f04f409a800511e2230c08c88a313a629f431e83bf109a057c01788f3046e2752017c13d026a001447888c30232228c4e98a7d0c7a178454f83bf109a057c0ae88f310d200bc475809f044608bc04b88ed05de137447b88f50a6e20b204fc3931186228c4e98a7d0c7a14341df862507f6137402ac48f11e900be017839314d9001e13481fa800b04f409a81190abe157406480050a1a015400388cb00962bfc2f085e71536072448081e5006a01bc03486d9046607bc48d83e1034a027c1e480df031e0e3a1e4c3c9018e2624078892b07220ebc2668927161210941488928813f00fc438809f052621fa1f0c5590ab6169429a892f097e16420e4c119026a232c57f85e7153614342ae8559076a1b840c789a1034a169429a853912560bbc281418f826a232c025811902ba21c40178069013e029443f891b05260a5c1f04007827a001402a81d3037e14ec22f818f0a1e001c466848f0bca1f741118235118a0c5404b4007831e143c232853b07760154286811900962bfc2f38a7d153618f441685a5034a001c2998902800f143c09a81190dc20f844d0815d10e600bc0038069046e027c48e82931101063e29d83bb00aa0464246818f03920ffc1fc8237046a08bc1c985b50be623fc25f890a8be7183c4d045b59192231446382391199072629d863d0c82190c53e85f315362bfc44f8049039214cc0d289a11189117e002813d00aa074c0df81190b6a063c22f85d1919e12a446a445f8ba214ec1dd804b15fe18cc53e8223046a08bc31e83f90722117c307c1a50b49117e2af855d0192117c4d08c2907ae24122dac5d10a1e183c1c988ab0b6a2332307c53b07760fe431e8a7d0bca08dc57f860f119d179629d87dd062e1f4a2e8c53b0776123428785d1119a227c4678393092a012430783fd0c7a190c2e48a9b0bf214cc2f2460f846a08bc2f2c4dd118d1746246850f0a760eec025807314fa18f42da88ad11562b7424a8235045e1374453450f8abe156428745b5809601cc53e863d0bce2a6c29d83bb0b4a06942da84cb00de001c56e8391005a03c40af815d10e516d629d85a5034a012c03985e7153614cc1118237045e117c26e8905012e0bbc44b85b5127113761eb86e10e11117e2868331066a0c1c47e809705c20bbc26e4055826a21544248845077e14ec22f80550b9e21641eb885105f21a9a02ac11913a629f431e80550a760efc31983f904460e5c1ca884f10b60bbc04b45cf8abe1564246848f10ae143e0af8af888bf04644e98a7d0c7a0efc2af855d01921b8442783970cca17441fc823110a2214c0f7838f075e215c24780f985222162002c13d026a074c0df81190aba156c00280f9055e217207cc55d0ab603e446982af87b60aba07cc04b01f20f6c49688b10ba6179c54d85331212117c111809705de143a299c235159903e602581ef0abe15742ad80c90dc20e3c1c883b30a66173c157893d0a7a03e22e7c55d0ab6173a299c55d0ab614cc2e7c2af125914ce2ae855b046a2424157c3030a65001609e813503a606fc08c855d0ab60abc37080050f421cc436c85330dbe0bcc35380d7845e08d447e400581ae15742ad800510aa212442e884f0a560e5c29a80f8800b173c002860e8b9f15742ad88a91162229c45286df0a6614ac1798535042a2b5c2e84005800a26a42e9890e800b15742ad85e50bce173c54d800500de0bcc01a85331211183e2ae855b1196231c46988c50a560e5c01a85350c610abe06b813d026a074c0df81190ab60edc15788cb1092231c469822f0c1e16bc54d85c90c8608544e882f311a21524296460f845e01bc0188888855f035c09e813502320abc1ea892d10ba22c448b822f0ba6179c54d845f80de00c444d42af81ae04f409a81d3037e0f841db8135023219142f3860f08be0bcc38388a7055e223a383c119042a1a9c11788a9055e224a353c119108a0abc421445f82320edc3228a7d0c7a17942f98377026a157c2ac855b0a5a14d438386a70312063422f87850f12215442c8857105b0e4c24783f88f0b0edc08c878510aa2b7442b478586ee0edc07b878503911a9e08c81350d4d1e2608c822f03921b640d289a08f0b069401680f08d4f1a9c11186728d4f156c29687850a9a24bc117885e827b04f435383cd03a606fc0ea81810ab61e223ecc90b0452217a353c0c9027a0ea42af855d0d4e0e3a3d0c85d122e08a448447319092231c11488c48d4f074c0df855b0d4d19762ac855b0b1d189646188a311da189447c46238aba156c1e7854f0a55143e44d85b51279137636f84dd113e231c44488d105f206ac3d044dd8a7613744578885114e0e540d584cd0cba26a226ec53b0ba6179431184dd05f224542da888e89bb156415787d90f42143c26e88988e3f23ec29d89408e130a4447f47078a9a2462382c3d711c51b862af855d0192) (q (ReplayFast.packedGroup 6 0x2b3c14385fa805b0014016803701da0abe0ae8876851304f44744281850209fc144848f11d204f449b428980120a0413f8005051200bc5d88764851314d4140827f078e002c485839707ee18f4143c5c90bf222ca142c8f3025a215a140c009125e09fe2ad85590b2900be286802f0e3d092e0e981b48473249c09e88de8013092c004422582422bfa004c225000a002c2ad823900122ee43a84239897223a2112c4bd04720b3a070c13d1095035e204838e8017088c06b80e1129a002c112812f0fb10896112822d045223fa112c853044a213a005c22301c2253400580d710a223f4119890d04f304bc48c4239831e001419b832b027a0eb414340e181ae002c11180e1012e063c1f0812f8ab2156c097418f800a0cdc195828102c209fa097c5570972163a070c0d7044600140e781d3031e10840978bfb01c2035c0028223031e1084097816100160cdc195827f09720f82097c005066e0cac0978ac1050212bc143418f81ae00141958335031e2b144e0418f839e074c60f412f83aa0cdc0e7832b08ae0a1425e816881af035c0058223000a073c0e9818f0db1035e0058223000a035c56280970472035e06b8851044e213a027c66910a608bc486400b801604bc0278223046e08ac063812d024a23ac06483b506d2230a115c22b012e00145628239839e074c070422b8a6a15742ad822b0b4a2422115c53b11d5031e00281cf03a6031c0c7c18f1589031e47f80c7120e08e4462864f05220bcc181890512120ee411584cd141108e61df8291120a08ac31e8a7d051108ae4168903027a2362063c1ef000a157c19b83310656074c06483b306d2177c0e087330aa6242a028c695120608ac485400b809e04c4111800510aa213c5608ac5129a025c00583ed07260e541f483eb10ae216c22b84f90ec9002e027884f0dc20f5c42c833103de0324195855f066e0ed42ef885d0446025c170894d04ba001456281a51582052c0988855018e0dc41b9800b10a6124c177885b0a6e139c32d8649088208e2005c0c7009e213c37080c9076a0da44248223076e04c442a80510c8e29f40e4800b0c89031e064804f109e0ed41b488490dc20f5c42c833103de0cac2af83370bbe21740988855018e088c04b82e10dc20edc0028ac5034a0bbc42d8537099a139c32c859d084a08e642b85e31095014637083d710b2253412e80051582052c1da813110aa07540e7823906d605a442b85cf0ca1013e064855d0abe07bc027838f07ae0edc1b4812f046208d4429884910b20a4c42080511096173c09e8857084a119c32985e90c8a0726091884c81f712fc42f404f825e08c411a822310a600361d983af072e07940e9800d008a017c424885710b60efc1488859084a013c42e81bf0085013e06384cd06ea17a407d400d86ee0884179829105260ecc1d7839703ca215c42d884110b20c0c422885d009e14dc266800c825f04c40978854826303241d483c8825f088c02cc8f1000a156c0e98ac7119606fc0908734808715742ad82ae800b07540e98005026204bc02182230b960f7c32786e1039209e442a823300b2246a13cc2230c9e07540e982350462016442941c98446193c0ea81d3109e240411b88ff00b32abc1818ae28087010c2e3836d04f20724002812f026204640648369075e0ecc46f839100b110fe024853280b3235c47288a10a7a012402c83fe8723238446e848f0522238a1b6c5c50086001409780c90a3909e60218005025e032413c83b306d909e60e48005025e04c408c80c904f210fc2e583df06d21b841c888df092a0fec31f8a9f0b4223622e5c0430b8f001409788da8b4300d44f7451d876a0db221fc005025e10fc1d788e0887f010c002812f01920db646d83698abe15740f785a084f307240218005025e04c42af855d01920edc370827906d2243c49381ef075e0e3a1b4c005026204bc02181c9076e1b8406482790776010c002812f0abe0cdc198832b0192236c47388e103de0ebc2ef427984f2125446f4279866e0acc195842d04fe0edc08c855f0aba236413182790a3a0e3c0f786d284f30cdc159832b085a09fc1b4836d006a098c0fd85ff153e192431f843f11be0eec1ff853504f2245449e83030b6909e6270855b0f6d0726002812f1095010e002812f1096001409781310086237a04fc5c700dd010e002812f0232157c2ae83bd045e010c0f683b50dc2263c1ee85cb0392274413c853b013e24f213ccadd07fe12342f2855f0ab2238413c88dc8bcb124c47145cb800a04bc46b40438086001409785c511ca0e5c01a804d023215742ac83b30a6618c42d88535153e140c170850e8b8b001409788d8808708bc1de804d0232010c57088ea8087046411783bd009a2b6402145b58aba156c2da4043872a0ef44e2867b13a214d424680428b6b0f7429445a587b60c0c294450f872e08d457e45059526172a250c4a10a1d117e2a6892e87c31f6448c43c98abe15740f78bfc841300fc0ae89a6839308bc026898c827b12dc28741358b8a2bf204fc3b50aba156417785030aa6250202ac53b15962bfa021c65d11f500be2ac855b0a6a163a002c11903a606fc09e8135000a213446188f100960efc01788f9013e010c4758059072e15742ad867b07fa123429a850f0caa015447940598c862a6c2994043909a04d4478809f0096) (ReplayFast.packedGroup 6 0x12a446f887d01e62304073c1251095027e06b849f013d02861de83971545027e000818f005a23a2029c0530142180202bc55f0ab23042004c001031e083c2af8559001224041d4809f00ae240a04fc0091202000447f820f0abe0cdc198855b013e1234248890511b20f3424581770551027e04f80d7841e0004190409f885a002448083a9000223fc0c780050abe07542ae81cf01920f341c7801901da027c435816904ce129436a409f800a002448083a9013d0186107833700c100ee13380a1058d00b62af8559075e057c2314009800623ac096884e80070004001818f0abe15640048903075e1174016849f12150026000800311fe063c00580050abe15742ac842d001224041de8393092a0fec31e80d70d0a1d3c3a2874b087a099c38b886b02ba130c073898f00762312073c00b000a0cac2ac83350766039c17880fb120d035e0048001041e0932028c0f3055100ee53e89a880130004005800501920ea4004820f0abe1574342838f079a0c82004c3a90002000c47f800b000a157c2ae80c900a2002401d8491120a236414086731189002606480050002000c1d488ff031e0024133886b013f2adc46c4051841e242c2518320807700ec34680d70ec900ee20984050d1e0e3a004c5350abe15742ac855b0d120e3c13f890a800700040c780050ab6000c04f80510752000c1cd8009007600040c7800b000a0324077821505c207f430285b71632214a10ac55d0ab2155428140ef8abe15741958559066a0bc449080ef05c608543af868b086e0e3c202875c80a3000c004803b0002063c00580050656156419a805107660bc414483bd052e2484171875f0ea610dc4cc429793de2a4c14b4289923624ac13182e30ea501460018001031e00142ad80511236027e131875a80a301440018001031e001404f8263092a1d5204fc0030002063c002855b013e2adc43782690eb5027e00088dc80a3000c1cd842d001200ec000800b000a15742ac848d013e0ef41fd8051133218fc55b82e105c62a7c26489ef1242154c281409f800600040c7820f0016001448d8263049a1d12028c39b077a0fec31f8a9f13de001c4374003801200040c7800b0abe15742ac8003123a0ebc22e848d013e246c1de899905c20b8c49085030aa62492001c0090002063c005800500060dac1b6837105120b8c3a3868b06e601444934373800a157c2ae8559019205841d78871071e101422e4371839e0cac5a2436d8002063c001836b001200141de836d04ca18643a9849305c6239449c84a112650db6004800100060dac1f1820f0016001414482e3049a1d1a1b5c55d0ab20ecc28185350aa6155449787b5126e00140b0887680070024000818f00160cac19a82f107660dac06483310aba0cdc2af80050016083c1d9800306121a143a28749071e0aec3a58473054d000e1d9820f000a000c286855f0aba156c0e986910e6a07044c7832080070ecc2af85590006118c0af88e70ab6100446f40038ab6249c200800286d70b842af85590ab60ef44cc848d08ba24dc2a98590852f0ef424a867a85130014499816110e909fe202858e842b1d643448753071e137c204875681df15643a3874f09be1d342ab8924800f00dc003409f895a249202bc45d093a0c82028c3a9000a21cc55b88e0805b083c190400980022244016818f000a0022016c00504c6099444a816110c500262ad875a80030144000800b005a002442f88fb077a274431e85c90512242a004c02d00122ec2016c00100a200b4004800b013e14d42a6890900ae105c42e409f872a15642ad858f091a12fc5e083bd07f618f42e488d90512212a02bc8f9025a2172028c02d001224b422f802d001224b448080010aba156c0e9805106ee0ebc294852b124e0bcc45481bf10aa015c005803501de2f0404f40ef81de24a40dac4ab050103be01a8057073a136c005800503a60f0c10a8609153e07ec134887102ba2c5c0744051805a0024496800111e2240426d80050abe15740e7832b03a60cd406481b505e2224c07781ab05c60064393838f10aa0f7409088ca80030004004892b076600140e7832b11be2adc06140018ab600041cb839300a1000613f863f0c7a190c54f85c915360004483885b05130ef411e40018b9200b4005828900022234427804d139d00061d9800b0aba156414b850305c207f40008a02852f154c2a4894084ff0ef4005855d0ab209fc1d9828907f60ff424685350cba140c170890b113a00ec0fe86050b6e217c026853285130ecc1de802d001615742ac828711f223ac44585490076140c17081fd0bf6172414485b511460bcc02b82148513230c092884c850f04b40918849076615742ac885d0a92140c18685b484ff002c47b827f025a216a13fc3fb07fa123429a865d127d03ee3a7874709ca1c92016c0fb00120014016827f0a1a083c19881d3066a22a418381c305f21cba13fc009178212fc004892e81f709fc0168009050e0a2409680fb17810a2647d84bf11ad0a1e00583c7091a19ec31e85c9050e08f442f4287801612fc42583c7091a111c33d427f921600b425f88d8805b09fc01642818abe156c0ba83d881c3038442b402d85020024497893b121623a41448937072e002c2af855b005a0ddc245829702ea220c46a8053099623ea016c00b000a00b455b887704d2))))) (q (q (q (ReplayFast.packedGroup 6 0x23340028a7708ca0acc01d402d8032000c006890304ca21cc0008131124e001c01a82b3031e002c09286ef110208244704019801a000c159818f000a0584016801904ca219a00cc0030566063c030400d80060acc0c7809f000204c400182b3031e016400380350002000c159818f00160e5c2d38605153e16dc31f800d0032015c050848d037100660068037000d003600380030566063c006812d005a23ca006c0010262001c06488df11c204941d783691181000600182b3031e000400680c71221003600088fd001a243c00182b3000e09340c7800b000a098c3a2812d11d90036003800111fa00d400182b3031e002c00280c907520034488839b04c607ec2ff86490032052c070891301ae12342eb85571231038624886508033000447e8003001a24441318007006a002c1cd81fb0bf629f41d480050abe15740648ad500320e3c1e783d3122e231c11288ec81af157c2ae83cd071e1b542518918801b000409880030566063c02b84ad1231001e00380010019001e000800710a1031e01688da800f000c159818f000e215c016884a814307bc00182b3031e157c2ae80c9075e00b4382838e813f240c030c02d11b10166493802d11bd0146330803b82e618e2003c007085a07bc00182b3031e002c002855f0aba032442a8859109e12541eb8263071e0ecc42d803b00a2276431f8a9f01ea210a028c855077e0eec424885d00be19845e087550eae1534264403b8a7a2132003c003001600142488855109e0ee44258007107e186433585ff0c3600ec42081c9109205cc53b403b892200ea003c00308ca0acc0c782090c71000e000800700062154006c13110a1000e003800300020034487800104f100360038003026208fc02c40078002001c00688fd09ba2412006c0070006003400080f910a1003600380030002003448980350002002c46d81b5118e1b7c07b88ec805f04940258512801b001c0018291047e002c00281d311ea04b45638009837e1caa003c00300120e4c1f1800b091e0ee400388d910962f041fd8643153610fc4504007800601441dc8009091e0e4c00580050ab200340308a9f047e00bc096874f0e9612fc04f8035000e2b3c21e82af0e2d027e11580c6805f00241c9800b000a073c0e988eb000e00bc43440618772123c212864d08cd0036004839300162134006863f07f60fdc29e853b050e216a006c84f00120e4c0058005153e001c41f800d156d014e55288c080a3002400088fd11b621441dc848f0726002c00281cf03a623b4096867b0c7e2a7c003886d005f057403580e8801b08fc006400980020024488813d11b5002609882390522002c0028009005e08fc2ad8750805f04f41424009800a0754017800911820494070402f805e236201bc43f115500be01b839703de002c2af833706620cac06488e311c20ee41d783fd0cf6177c246802f11cd00de00580050c7e2a7c470816110ce00dc567825d00ae12cc4744009955e29da001c18f0006028448e4003800623fc000890d0262246c1cb800b00a224840048053123e0184336405391de00044868131123601444908009000623fc1cb800b0abe156c1eb8053013e123424588dd02ba05d443788c90a0a001a04fc001121a04c448d88ef00a60144490800911fe002c1ff863f153e03d444840618c7e2a7c003809f10dd0146000890d0262246c0f788ff0abe0cdc2ae8331065603241d983690bbe0e3c1db83d7123e123c49188c9072e23bc091805510a5000e47f8001121a04c448d8397031e002c00285590192000c43780d7123a09a40038a9f0c7e014449083b300c20da43ac8719119210e4552885280a323fc1cb8007153e18fc13481e5001223bc336891f07ae039c029805081cf1564029875881af157c2ac86e280a315742ad892500a2248c181854d0a51014617b84cd077618f402887190d0210bc2ce4051886210f4343859c801314f44774003800a00fc07680e9039e074c5ee40018002000c004805100c2246a050c02d11b9027e0ae88dc80c323bc029c12d10a50146000820f06420024000820f00a2128c49240518abe0f3419b83310ab6122c154817711b900260048001031e083c2af83370aba0cc42ad80c901ae01441d483cd071e014c030848b055205dc470855b04c61b5a030c4a5094623a2029c55f0ab2127422e405180120014029826304ca0144493816110e1014604f80d70012014c13180030002063c1078005066e0cc401680510142249a029c0d7001200040c7805301ce237c02b89270736002c14088cb00c20824077887081cf014c000818f041e002c073824d104d039e06b8053013e0a04000818f00ae000c24a80a1919a049442b409f800203cc06b405381ae00040c7800500a6027c0b0802d10e202840738860813f035c04f84a911be035c04f84a9000203ce107833706620aa4073c00501e623040738002813f014c06b80030002063c1078005066e0cc42648051013e028407d820910ca049441f40fb90f6049442040a1841e0cdc1988ac2813f083c19b833110e200fc0ae89a70551014e24680d70012000c000820f0016001419b8331013e014c02880a1124e232c1cd80ef8b9a001a050c331066e0014107800101ae0144004800b0cd602842fd85c90a6a002c2ae855b11aa0e1c17982a30e3d014e2468053000a) (ReplayFast.packedGroup 6 0x10e203804280c30e1419340478002235c45b81a911c901162a88bf4801b000400688b9117a06ac443400d8cce06a40d6888a8013237c00088bb11e200e42ad81d310aa049c006813b0012011402381c10e69011e00088bb006623c4093855d0ab6074c1ed81bf0a5614d42a280471255002601c800d000204ec47888bb10aa049c0e98008801b008400088bb10aa00cc47881270abe15742ac855b019622a40248061001a16c42d78a9f152a172402e8241123624ac0348369071e243c1db899680d3000445d83b107562404123892680c321542ac855b008a0184480823300e50186065836911e222a40248001117600cc09381d3076224ac12085db153601a4030891b014621fc577817315c501162ac855b00ba0112039c05d123501862ac855b00bb12fc2ca404f80020e641ca88bc808b013c48d8855045a243a021c421094612e4190403990be01740308073125e00e40218001047622fa01cc001117e01cc497805d00c2217c01c80450476246201cc073128224bc47d8001117e217c46a82250bc22a5401c889c808b01ec02283df005101ee039892f00ba018442f8001117e08ec48c807b00c223ec00088bf10be049c09d873280f7032c03d8073125e0174030885f06d20ec448582350fa901ee02e806111f6000445f81cf03a624fc0d981a90f4501ce02e80730c462502039c02100ba011447d8001117e217c09380330abe074c19a80730aaa24fc12085d514fa089446a80cb07a601ec08a407391f605a402e80610002073c0e980f303661e8a030c8fb0a6a018405f89410a7203cc49f40618a6a23ec000855d039e15642ad81d3125e14f438f893f0a560ddc052405d82ee017448c864f03a629a202ec02102ee032c2af855d00c224bc1e9838f00ba04cc474406191f6000445f885f024e00cc1178399116600342d88a9500c20362022c1d3008a06fc02288fb000222fc42f81270abe1574081805f021a042448c899b00ba24bc117871c80bb23ec00088bf10be049c0e781d3074a0e9c10c893f0fb206a4392404591f6000445f885f024e157c2ae8331066a011402f8919116601744a0830705f21cbc3e881070fb208bc4cd83a7125d017602f891910be000445f855d0ab60f74295854f0a6a08ec4974045808a250402e80438086246202ec8d511f6000445f885f024e0f2c02e85e700e5017646a83cb008a250447d8001117e217c09380330c06017449f82410baa29f4039cae7116501762ac855b0a92108c57280bf05c2242c287892e808b23ec00088bf10be049c01988d5008a01cc2f08a95048224fc2f38a9b1166003403480b91232087402e40b995ca1f6202ec8b3008a000445f8033018a075402e88830146249414881870d2e1e1c05c80930b4505de0e981be81e700042ae81cf0ab2074c0794169800222fc2ae8559034a06a449f855517e903ce0d88bf4817f15742ad8bae814b06c44df4061800222fc0d3889c809715642ad80f2805b0cec1b0402789ea06da010c6bb0042009c36840218da200841a4806080431aec010802d0ab61b141be838b03da1acc18d862b06ca0d6c02580a515061b2c28185990d5e02fc26f856314be09a44c3415d858a0c6a0a5cb9f023a04ac510413d825a04a44a84131867e2aa454840fb812218d207bc97101ee25d207cc0f901f629c429c8a4a81f714dc29e8a5081f3293c53c853b14dd03de113897a81eb0c1418d40f38aae163a077c9bd137100861598020804f0c5c016855b06b6008405282ce80430d6c0f7802103e2009c2f782a681db0d9c15d835081cf08bc4b740e18c2a18ba063c14916f502762c48b7a805b031c0f7802103e2009c1ad8477056200b416586af067a027455383550b1616240a4835d0d8a1b2c35082770c55035e2298990818f0acc01640a5869a2a0a016c1ef03e20d6c01640a1934a12d42bc409f88a60e7a04bc4e305cd01b60f082e880c3156c32f405988aa2ba202bc1e30185014e0cc851a80a3165c3de404b8ab20d3c541403b858a0d8a01bc62b06ca0d02017c23512e500b623b82a680330ddc1c08460801b01240198a7480170924175400788720cfc2b34005800a1d8c41c83f310550016002876107de1d22002c3f107ea20a2001c2bd1061000600383170002001c0018005158a0cdc0e783310656156400581ff09a1002e0008abd000f073c000809705de00141258ac480070004187830d012d000600280030566000400c8a7700be0144000813111be0324000801906d20ecc0068131000e000c005849511b2168454f863f11ca2f041ff853d11ad006600c88d9000600340058007000204c400c88df092a168454f863f00a5006600680010262001c001800b0032240446580350736098c02581fb0c0a16dc016806d024223c2016c0010262001c00182b3031e028c052887f041221c200cc00d000e000c00584950726006401788c48033000c0068495000e002c2d08a9f0c7e2a9400c812d118500660058007001a000c24a85a1153e18fc55282630566063c00287550cf60ee42e8400d800204c40f7800700060acc0c7800b0abe1574064800d0032240c493803504ca21cc016893107ae0e3c1d98933006e2334092804b11c2082444080a300da16c454f80f5112900de00c8001005a24c4002805f0cc22382016c01911c200640018001005a)) (q (ReplayFast.packedGroup 6 0x1b240f481eb067e166c31581ec83cb1ae433f81e50d621b3c34e835b01310796367833b06a6078c0f281eb03ce088435f82c506ba18a4315862f0c4218442d68c0105ca136c09a89a5085a161c3618537093507c61a981aa839f0cfc0f88a90839b08b409941c18b2a1ef2020c1e3069e010402b41ab83d607a430b41a984aa00a20cac50d05f5060e1ad8b9882df05bc37d4159852a076c5ae8be4811f05640474121949625ec0908a2082fb05040e5819f02ca055401f800c828b051452d822914c5051611a822f14a9026612981e3045a02641a38559067208c4064814705b200a403d8145177a087c006417788aa16244c841698f721eec41a84e51075058e4b381211435005e00b82268267005c10c4123802e060a08fc0170329047600b81aa8237005c0b4410f802e05da086c0170351017600b805c8043005c01040d9802e0362083c0170265040e00b812281e7005c08f40cf802e046a066c017021d032e00b810c8193005c08340c5802e040a05fc01701e5023600b80c480f7005c05f4073802e01ea030c01700e5016e00b806080ab005c02d404f802e0152025c017009d011e00b804a808b005c0234043802e010a01cc017007100ae00b802a8053005c014400d802e003200fcb0b0ae9005e00f80cb047603241b7811d071a033c0e686c7002e077c0ed86930d3e011406989f30d46070411c40178476046400b80cf011a2f8c00f80cb047603240468693039e1a7a046c1cd003e032c11d80c906de04741c4837f019a05f40b184ad011a11720a7c0d3029d047608e823b803e1cfc34142398d82138434f414b897612c44c840ef937203bc533823512f1047606580c90183102c50f89fd023a25b205ec14b173e27ac0928a0e803f1b3435b82390d36033c1c2855b06fe0e3405c80c1154e12d405e8af7097e062c064867d0d26007c35582bd00c508e60e686c70d9a19f435e86b70d3608e40c4869306aa08da11cc55b032e077c5444237858a11b2012c33f15520d0200fc017019a007c012818d0d0604a4069869e830b037c5ec40ff81fe026c0c2423185ae10320dcc4f3172d05560c58a86826b078c0aa4035806a04d2017c231005d008e2c481b8802b0054011422d8696096a09cc1db00d5036606c81388457005c56441d581062e2a052c1d50149089e1ac8585028e06aa112c1a109b108862c485768433182c244814700f5085619f874083a70c240e9420d8ab23052104c5490af907fe11082aa80b3078402c40a183c60d3c05041fd812218da0f8ca9909a907be1aa802c83db0cfc1b041d380120d12038c439058201c20e0c54b0381073e069894913da04844f14059831601620e6c55903c62a220e4c5971541070e293860a8373110c2c18325065e2a840e6842a830701ec2bf417f88f21612034c18300d205fa0a3c147051906d61a780c280af0d3c02b41b385860c6a0a6c3530059008e011801d029906ae291851f005102660f1834f142101fe0a08085013201fa0d4c34f132226940bb8c2a832b120c23e8028831f15d41928581151201ca02ec38103320e0c1bb805c82ef078427481111542112c014416987aa2a84213802a8083010413e820d076215e2010c02105d9053601089b6827300841944133804229ca097c0210add04a60108a7e8247008413a411f8042302a08dc0211811043e0108c0c821b008427b410780421202081c021166903ce0108bd481b3008459140c580422f5a05fc021137502e60108a06814b00845a8407b80422cca039c02115e101a6010824480c300841d0405d8042065202dc02108dd01560108514809f0084530404b80422962023c0210889010e0108a568073008418e402b80420532014c021071d0036010802a801300e4004854d0a61002602d8009005200e4021800d109608dc46e400d807200a4004805b001a010c0e981c10096011c426822f052623b2025c00900b621741178293122d011e00083e30272012c29d87330aa6011a021c5590ab6017402188c9046e2122021c5310aa6013c29a804b0ab2156c1df8595091a0fe431e8a7d008623e42e988b08087012c4e988a30ab615642ca848d077e013c00081d3039e06cc02583e300aa04ec021885b0352211a006c0390a620024014804b07c600e400081d30a9a154c0e08061027200040e981cf036600343904061866e0cc42ac855b00ba165425482ac80b70024014804b07c600042ad813b0ea100a6039800907c6000409f8069007200a42af83370662156c0e9806100b60ac415484a707b101ce01c80090ab200a419b83310ab601742ca84a9054d01a601c853100d205d401c8009005215642ad8595097e0c82034c00907c600e42a98bc100d200040e981cf0366156c006872880d301cc004402983a6193c18183df0386262c563805f0ab2156c014806903a62b1c039c3e3000204fa034c18d0b21018650581c3021d012e0008061009622e2030c0010252048c45a40478002074c0e781b3008e1c82025c129023e230a021c001108e21340e988490382046c3904009801200e402184bb0095010e00480390abe15742ac8043008a04bc2ab865d00d2000446b88b7008e212c46e812700c101a6010873f177501863928233045a236458288da80870084000855f0aba073c0e981b30432154403083c9071e0f4c02181370841) (q (ReplayFast.packedGroup 6 0xa362c585b8841326941ad8208830b078422d8184833f05040cf428983be01220f4c589004607a4091c3770245098e27684fb019d068e2908073008e068a091c4710245097e337825f0ce908fe0118589047e1134550418f8b1611e4131850b16e104460ec855b0b0e13d458081110896063a142c13508b6112c079899f019d09de041843b09362e8c0a94271857a09c213ac0fd02750946127809108ca2c8203ac0750e0104860008120817f162405f42318b5a0c02114c2bb1711044e19e811280df0cb4037400380060942030c58700c105660e88158843b1574118415583c2055210bc02f0079063e2c3818e821b012c086421383c211542bc41e983ba010c2ba41d78f9a10743b5411384e2107421e831f02250416082871a8347077427e857281e318ac4f0862e807f03c401f8056823b0d5c08e828e83432edc0be4121828204820b1c163145904ae09589f482fb07ac20c401f8ab226441a7801e825b131c26282ab0746085c10d841e805304f44bd401f803e00a2092caa10ae60d1c52641218212075c0d0810b02f904762ac834715a103b61ac8b9a81cf0484073896d024a287a004c3371766002206cc0810c6902fe1ac887881770d2c0834017818a005a057c25305960a9a051ca3b1346028c4b340ad83c213c4114402f861a00ba024c55b0282075a017c1e9009200bc0bb80c7025a0d541b0862b06ca09fa017c30f005d00c60ef8284805f07a41ac802f178e0b3c05d851f0a4600c41a780ad005202bc083821d14f502ee0f48bc7059e0d643058031069e02b402b80af15ea087417a4031978e03b41888599006100be0178c17059d00be024831103d2305c07680bf063618ac1b280bb008202d408e81eb060600ba05fc1e90c160124188835901da0c6c315836501760d3c02080b500ae021404480bf01b2003410e83070666198c14f8c2303d600be01786f281b30d6416e8c1b03460c1a05dc5990a0e29ac375827680930c440f48049069e0d642ad80bb01b209ec0d1c2990b0903660f483590092015c05d8177182e0c3c07682cf01020c1c07d8662817f0b6c183821d001a068c30640bb83d201240bb8c17061e03b4167805701020d3c0ef811b060603ec15540b5889602ac09a40ad869e077c05f8483026a00a408d823880930c340244003858a000a024c1e903be012406c8ba10f0501262cc8c1705020124283828704ea29aa024c599182e0a04018c1a505e60c3c16789dd12f226bc0568049006202d42e1821301750a1e14387af104213944014287938e1ec426f87a685030b1415e87f683d307a4381427f8dee1c041a086e884ef09dc38940af83be02bc14242778dda0d04386412d867e0cec38740e7825a0482017c977005e039c5294273896e0b3a0a2c31b0b8202a207bc14501ed059e014813481bb022406e816683d30a045e38273067e0cf413b81e9106509ce186831105022f1c1aa87fd057a0d8c3cd862b06ca201c411827f04e6209213fc55901cb2a043e740db8282062454280db01ca09fa06dc18901b62612140c30d06220d543d98807005a18ac1b283410f36209414087ce850b030c0dac08503690a060ef814103560a042cb89a51322116c284428188aa016409a83b30a11055622a815484ef0cec13b419f833e083213fc085001909f63fd87f106821e9213cc9a5026a11542cb4277867a20ba13ac30f059d03660c5814106b211e40bf8b9b0a3e148c59f805b030a0362128c70b05761c4211fc07315e5013e224804e80c3044403040e1867a07dc1af80e104d900f601e82491022162413a403d807a20220dac0890019035621a80d502a500f640886f9007a0b14405406f80de2baa087c5870222043c27480c50a2e15fa01ec80b047e1dcc3c886f9049209dc406834f03c615641ad860b091200f43f9825301320ce412b801d036a020431a8091055a01be5de82c9161d00f61aa833d010610ec58a862b0c5e17ac30985bf0b5a054c137826d014e02a424b849b0bda0c0401e8251012a0f94037864b08d109de2c38275954e1e4211fc24903c6156411f87910282075c3e2819f03c615640a081d70c1612240de818700f609a60448056847f09241a78587047d047e08f8af484cf020c0a8c43b02a100a622d844b005109961f384330935098e5838479082a162c595857f0a22016a0dec1bd09ae2f9a124c249101d09762078b5284b70d541b042578ab6094c12ac60b06b6176419c42498df2202419f8257101a09541aa82410ffe096c3d48a910cf217dc189824906c5096e063881084ab202437c880b04ba095212bc79104ae096c40486f9101609761aa8237182e1dca12dc79104aa095e598881084ab1be440487f3057a202c21b8410849b0fc40e38542825b04b412b41ab8aba2afa08bc1ab022d003e0d5800e8497281416c807a84930b0c3f2424781fa2d5a0bec05b02f909162d48a90848309cc54c802c847f10a4087406d8b1201b211dc347007215c211cc2db1699008e23580228453116c2bc422784b2189a10fc08100ad08661e781eb0835079e0f1820503ce015a0f8c0870116003208dc57b023507ae1d283a3026907a616a8349061213fc59e82950bea0bc20f3c27d02690796185830683571ae40d5833b0d620c340f286b483570d540d541e58d720794356833d03e107960f286b906a6) (ReplayFast.packedGroup 6 0x332027c79b0f9e015c0458087009e01e2063c3e304e9031618986f28183094c08e40b986b6087412981e300ae0264116811e8143078c1104037806e053203ec1d30079013e1a5854d0a922ffc027857080f320dc601800c80ef0d4c4128131104501ae3d8827d083a1da2034c01d091201ec1298956804f009c2cf405d85b20522021c43b0576089c1ae4027854a126a00ac3130fd900060d28053002a0c540008b27004e031c3e7402990361bfc11b8820804f00a40008027002a0c5400a84ff000206ec58981b7169e06740cd80e3019201ec5ca40178b1621e200ac0150086005c59887ce808301043814043800200540638b270f9d010641282710ff900a6034877c804302fc3be401783b606640658322802b005c00a815703b60084188803d00521dac1aa807706c2020431580c306ca0d340eb40298ab6076c0cc805d06462f740d84021802e00540ab8355004200f43be8033029a0d8c40082c50ded009e1aa8b270f9a1bc411b87c880430c4400b4015869e015c27a8027171e0a7403e8015169e0ebc0b0819d019201ec5f78020802f010403580170052015c040803d00860a8403bc35506c218a431785bf0c421bc43e487c3058a0b4c053809109120d6c305850d1802083c5de87c1087603c2035c02900d300443b58043828e01e200bc017008300440144017808200a433b835500ae005c040810106c218ac30987c90de21f04140843b0c6a09bc12880f4808300a433b876a80531df4014835502ae0d84019c62b06ca207c003882480531df400081a5069e072408c842d00ae02041aa88070e06207c411802d058a18ac3178635028a17ac2d6809502a6126c1cc803307de2a7200cc3550245004e009802912d9004e0098bf713f9004e093813d141d00460638b0c80030044009800100ae0d3c0cb813903a2067402185970392269427e806900ee01a42ac809b019204a400c804080872e0c242847f018a010c5ed8106809b0134303823c808307742288be3090e08aa008c0130002065c020801117ca05641868313050a10841214011832e16640ed806b061e10840df80b902c604ac2fe820501ee08540d7801080d7065c2cc80b902b6058c4c08bd28083000458640138332004c0ee806b00ad004e0cc81db15b601ac14a8c2c80232f8c5138011022900060ed8001018e030402b8bf10272067407c80a109fa01540a58041061e079c0098283132209cc077873701ce17f44aa817313ad03e60608057027206740e88bf103b60004020830f03ce004c4c8844d008e058402a8ab303020f4c09580f70e55010618c801305062644020895b008d03060ed8001018e164c11d8175052a2f940ac830d06260a1404082490a5a03e44c08b41083e0f4c060873481f3164c07d80e70bfa03dc0d187eb01f206bc13140fb8b261cac07b80ef0bfa0acc255818701f61b6a0bac1db018e05d44c0896917c205e41aa83610c560d944128211104505d606381db000208ec05c8593051e039c2fe820502e605d44eb428f8476031c2c981db00020c6405c80e70bfa05cc0ba82cd055508ee0ed8001018e08ec5f28159061a0c4c142819d0486260420f8055174d090e296859304861cac09581af0429090e07b8aaf01dd08ee0ed8001018e0a3c4c0823b061e107c513847507a62d3c0c0423b8b2609242968319048608ea147c0c70b26076c23d84c709820b2c1bd894708a22d6a10ac0f90fd50816616819d12a906fe1028b9282b7164c124852d0172056c2fe823a81730d5410a83610c560d9439c400183322b6c0df810b064628345ee84cf000202e2142c2ef1725048e37f81230e01098e09e8a5113920be4523423186760534169861c842308444034227846218ba0d8c4eb0171032e24380ca834729c453182f913bd04ae51e812b12cd04a65f081288293156c1ad85ba8287094c1658357015e2bd410d8045808a2bda091c2410ded03861658122819b00b4400405380a61dfa047c2850ad6050a02fc2230631014e02f879b00a61e0a046c2b501c1017e02f808f019a068c280879b0f06052404641a383b60c8c3c140cd8ac2098a047c05f0f2a0d5419f83610c560d940ed85610f060c8c26d8563051e10dc5e3878c80bf017c3cc878303461e6a02fc7990f2a1e6c3c1805f00f306640ee80570a5e06c45f98079011d017e37382c5063618bc2df834b03321b9c0ee8057178e2c5c2978bdd010213bc4ff89f7014e02441ad80cd044e2ef4037805f17510a361ac828c851f1e6419f85a90f2a001c3b3426386aa098a141c1dd0aed098e3cb878f04821e6211dc9c3146a0be452141d783ae1f02101c311007906a62928521008a0a0c55c8203035108e622d84fb0269048e0fa89e6807316240118123007107260ee829d0391051e0cc8bed03ba13f4277811b018a2ac40a3810b0085046e1a5811b028e01ca05dc57515420eac046401786b208ec2c2848508fe02ec02184590472005a11dc1e3069e147c291811b002e051c22c80ba807f078c1a785b3007d07a60118af310f20c9401540398046162411d8039089a0a3c02341a3804616240f489cb0a4a068a05bc597016d01862c380608287098c0a18b84841305a4338410f856e2dda05bc991016e2692086c5870852082423e810c80c3043c19285830b0211fc030428f80e6267a0bec3d302f9)))) (q (q (ReplayFast.packedGroup 6 0x206c1aa86ff04e220843e580391045009e19e8355009500760078013000e000401b801d0f8200e43fe401d800e003c0008013006e015c00d80810dea0a0431a8091061a1e343e087fd0912182c292801986260b3c0ff400f800e04040098001001e009c00e8019050e020c15e811306362014315826b03ee0c3c3f6401d804e003c0038101002600040218355009e0c3c1b0862b00ba017c00e880680bf0af4041801d0f66138c13581f70fdd017637486f70de6138c15a81f7043e09aa027c01d1045010e0008027001e001c0808013016e010c1aa804b00d1010e37381c30de1009e00780070202004c000803d06aa0d8431585eb0c220d9420e8027024601ac410880501061f3401187990fda012c40e8b55029e1d02013c00702020d541b0862b0bd6003c00980010632009c0168083008600760f1834f0039010e3d987cf0f362d5401dc14f0e8500b604e8702804f001c009800f0632088c080835506c218bc2d685bf0c56184c01680270dee200404182bd0876010c13682650152029c01ac0950069009e0008013000e0404007803f0ab202dc016834f06aa0d843158613007a0b4c01d8083057a009c271823100ae07cc0258795009e098430b404f84de093c12a404b86c218ac020c5eb04cd009e15e87ad0f3e014c21d8043004e031c391403b869e156408086fd08760aec10f826f00ae093c37381f304a900b61aa83610c5617ac37f82671035003e003801300021bd401b800f061e0d543f8802d0c5a16ac31785ad0f1a00043f18171007602fc3fe403b8fe21fe43d284e30fee02dc1f783590a7e2e1c24c400f8ff20d543f8802d0c5e16fc31586110bd6040437a878d03c600041a787a509c61aa401e809704621f0405980b10ffa015c11f80810fee0a0405380d50126025400785fb00be07ea01bc5dd0f4a1fe43fd8355048900ce28686568053297c4d08a128047138c60c4013800e0004009876f0ed20cf41aa86e5057a0d8c315836500461dec1a083150ee1008e009876717221df2009c0230026107433c85f7067a096a009c01300460cf4003870106aa0af41b1862f0b7e00cc3a080290f9900ce0ea83170fd900a61aa833d0e020af41b1862f0b5a18ac2f5879901fa09dc40e83c10081004e1018023005206e410f80130f1e2e444034013972e012c201839f085a16341a98001007e023418b85490f7e0714009810b020900a618a8007021a201c0a6862b0c26008c10f881f0876043c18b87ee8047001c1aa86f500461fec11b87f70f8200a414680408053001c01187fb00021e943f98037062a1fc2011c0070f1a2e443fe401d804616244d28a4d00562672003c029000e0d5400e877b006600f401d830d0ee2090428c8778807700cc01e8007003a00a44a287668067001c00e877b00021da401b81cf0ee20c543bc401d800e00a400e804f0ecd0076003802903c61dac3b381cd000e1b9401480a10eee0b1418d87670c5e16fc00e400780520d34019805d005200cc0508007007a0d4c01d831300ce06cc043406786a607b4380403b807a028403340338066001c186803b06aa01e201dc1ef0ded00ce003803d06a605340198071036600ec18987e9046e1fb201dc15700762002038c6fd0e021bdc03880c48067001c01e814d005201f4019815d100101f60a686f700670c6c15980b8800f00a41a68007006601760a4847717420b6c5ac81428067001c314862100520d3401e835306b6052423b80af05a2083c0ca8182800f001c019802900ba01a63ca81c30f910176188862f0b5a0b1402e81c301da1e5c2328499061e0fbc3c5405d8f06013e1a6814905fe182a003c02900660d6431583650ab60d3437e80070e02094c5ef8057011607c403486e6806700a401e83530066013c02e82370f2a2cbc3e4406f82ae1594272880080bb1e6459787cc809f00cc014834d000200fc1ad8103009e017405c809900ae07c416487950f2e064c029878312fa1084547871a809f040c31685ab069a013c3d687950f92200440d860b04ae138c286817b0a82071c39e404f820600f431785bf0c561844162801d0f1e1e5c34c80530676025c05980b100be015c3c580810592029c0548063012602540698116803b0d340a4860b0912095c00e805703fa01ba019c62b06ca00a400086fd0dd2001c38086f103c600cc116837900ae07c4373811b106d00ce31583650dfa001c38081030dfe00f4378834d0dee138c11881f500be1bcc16489e708b204cc37340298efa00a40e9804e805300041aa8703005200cc0d9807d0626021e0f687ec80fb00040148033007a019e0ab84d4809f0004014803306aa055c1b040338c560d943d988250682187c4038315104500a63818355005200b4403831303661fba014c0290e061e6c01981d3000200a4381879b0066078c4ac8453013e0d3412982cb018203441008992806718bc2df80d70f9e00cc18980570fde0204161806714821d0a019c03d03c6256426d8453069a201c070823080530d540008033009e00a404387ad103a09040e7807d1001021e1aa804f0e0608dc412404f8e060d54027815d019a0c6c16183130fd1013e40f87030066165c4c8842d000200fc162862f0b5a126c1f188230f360c043a182750f9d00ce1aa804f0066021c0f6881c810f00cc0ae87028067013c019407982ba) (q (ReplayFast.packedGroup 6 0xa6c10d83c50be21cb42b58225008d006e25681eb026a293420f4017800a003c5208024801300043f34005802e0004001803d061e003429885990b2e00fc0048005032e108400cc001145227c44d581a70f5500261ac803f069e00640c981a1027605cc305848906060bfc0048c24803304dc0be813e801b000c01e83110019004e00080ef017a1d22006c001001a003c00c80130f8d0036000800f000600f40a081df00fe006c02882790316115402c847b15be03741d980ff061a1424269800c80370004001803d001e070c3e3401180020822001c01f00021eac0128001001e000c00883c11031004600087c7000200442b081c1165e003a001c0011032009400080110ac2006440a84e10df6003c001877500361cec50e80d3004215a43fa80390a0e27ea010c0010eea03ac10380e900422c943fa4021887a020c4c1401b88f2063407e816d0d4a0604292825d0149000e00782f3000500662cc8016802300440078001102e2e4440c401180022df40118011103200940008817007e00043ba800f03c60d3c11f881305e6182c1ad8525004e008404c8b390fea020415f80190122029c02085bc8033006c2448018804f00043ba8813102a065c39d8219151d0086305852106b60d3c0bd82df0672096406781eb04e90046000800f03be0504010883d00a209e422a818b00b2055456f80df010a00443ed40218042009600087c68043003c0108013165d008e00086fa8043003c1798027005a012200fc00102dd005e00087bc801f00043c9400984a62c42003c47b001100060038c17001e0cf400087fc8027077c00f4011828206ac02a8012801f001c0ef800f0022005c00fc07f08f6004a00bc0010f9d004e0c58141035600cc085812100b60592008c011006e0d4c00087fd103e18ec4124011869e001c00780010026016410983b30021004e003800f0002004c11c801080271564003800f0002004c07280010f65004e1a78007001e000400980ad002300443e74013806e003c00084d50c5a16ac00980170fae1f84271824d0fbd005e0038141000200441bb8597003d004e003800f00021f3c00881850e8500461a7814103be067c0d5820d00620324084809b151500261ab8b6d013602bc165834d04a600245ef821b067207c416d8044801f1e6c000c00f000e00040c7802f0007077c00982888003000c000800f0ab62d9414480db1502005c000814100222a9c30584891696145c2a28b3f036e057c097401780060004007855b16ca0a2401781d9022209a403d860b091200d2001c003002e003c597879e802f000c3d6800f00061ba4162804b000e0184021400f80a6000e001831500060084027815706aa003c025803d029a0d8c37b82bd0fe1003e1ad835500060694315836504fa09fc15e800f002e0092007c355001e2cbc3e6863b00dd003e3ca83430f31000e027804b001e00ec011800702ee1c4400180430f39008e007803b091a008a024c60b0a42149424481e3016a01240cf80f3180a059c039803500f60ecc044816a8047012c00186ff000e010c3cb400f800e008c01d804f001e012c1a7806d0502010c01687828047001c027803b001e0d3c0368281009600f4011804383c601243058489006a024406c8056804704041a7806d0502135431685ab0c56184431486210f1a1e0c3ca878f09c60b4c1188023049a07e438d80570102010c286853f18020ef402681448087300c4d881b4801f012c01e834f0dea001c19e806d0de2135437e862d0b56010c37b84e3049a1b743738189001d013e60b8006809700bc0034043800e00b437840398ab60d6c2068aa70c1612242cc82cb16b200e40d4403b800e00bc01d81df05122c34009c4790066004c305403b8076001c017803d039e1e5a01dc0070f3200bc3e6828903be182c2448b2f002600ca01cc08b049500de10b8006806b004c545403383162a32006c60d001900963cc80250f1d009e0f084550b120494013402d83c20d1c04780ba803f077c00f40138b6a004a013c58903d10086081810c803b014c3c0401586ae0792009c1d10379003e22780331285001e00a800f00021da4009877906aa001c3b786e5057a0cf41b1862b06ca187c3bd803f0c5a16ac3b3877d0ed600e418987770ef21db416783ef00c60d6c30581a10a1a26b40d6853e802b003c1aa80070ede00043b48771002a007437282bd004a1d9c010877a803b005400780130ee20d54003876f0ef200043b4877305a61dac00e877b069e078c3be823f0ecd0076271833d0c3e097c0124015801e001c3b7877106aa00043b480130eee0aec012877b0ef2167c3b380b7007e18b42d584e30ed6182c28685410a7e071c1f182750e29003e007830d004e007401682bd063618bc2df862b0bd6020c089800f0026000401e80350f321ec43e6807708f22da401b874103aa005201bc18d048d00d60418035007216245538782806b00fc3e787b30f3600ec0c680fd026d009e007801d005a020c15e811305c200dc01a881d000200fc18d87950c5e16fc00987c9004e0c4c3f481d50e7a0d6c0d08274806b0af418d862f0b5a18ac3098083087608a41368635028a09942f68034804f009c40f402d803a0cf41aa83610c560d9403a80570102010c01686fc80870cf41aa83610c5617ac0a84037803a003c00986ff004e) (ReplayFast.packedGroup 3 0x14001803d061e0c340068559069e078c01f81e7134a26440558a4d008e00ac16d84d3001e005c00584b7156a004a005c009001609ec23d828b002a04b200bc025032200644ae856d0011003e09f84b7000203bc3f3400780020014001803d061e0c3400b8025000e151c00d850702d228aa003c001002e00940028003007a0c3c186800d000e141c2c98169149225ac1ac800f02fe0c0c522822f0fcd003e0c88a2a800f005c0028003007a0c3c186800d069e00fc0f3800f004212fc0034025800220543d581c70e75001e003800900021dd437d87ab0e761fd406982b900c500862988009001609ec17e830308f6))) (q (ReplayFast.packedGroup 2 0x1c0028003007a0c3c186800d069e078c02b89a51322035c0a580ab149a1274257802b152e003c0b687c6801f2d840518022801700040038003007a0c3c186800d0016141c0b4800f03ea26840098a4f0f8e09d40124013800205a4283800d149e26cc01481a70039003e0048a5f14de08d44bf400b800e) (q (ReplayFast.packedGroup 1 0x240fa8065074e0d34105808b0186072c52780290f8e00941e88a2300390026000830d02d2141c187800914be25fc1198a6b097a0042007c0010016) (ReplayFast.packedGroup 0 0x7c001803d062200040068003007a0c341878005000e002c007850702d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20303 : (runProg 6 (evenMask 217) (s20303,get4 s20303 0) p20303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u31 (R u29 (R u15 Z1556 15) 29) 31)
  have u27 := (R u31 (R u29 (R u15 Z1565 15) 29) 31)
  have u23 := (R u31 (R u29 (R u15 Z1567 15) 29) 31)
  have u63 := (R u31 (R u29 (R u15 Z1569 15) 29) 31)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s20303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5734 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1750,Z7531,Z1750,Z1750⟩,Z2654,Z3637⟩,⟨⟨Z247,Z6152,Z247,Z247⟩,Z1972,(R u103 Z2829 103),Z4253⟩,⟨⟨Z969,Z6548,Z969,Z969⟩,(R u108 Z2220 108),Z2992,(R (R (R Z4857 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z1196 u95 95),(R Z6977 u24 24),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u113 Z2511 113),(R Z3260 u95 95),(R (R Z5516 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5750 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1815,(R Z7622 u64 64),Z1815,Z1815⟩,Z2679,Z3716⟩,⟨⟨Z357,(R (R Z6248 u24 24) u75 75),Z357,Z357⟩,(R u103 Z2021 103),Z2870,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z997,Z6620,Z997,Z997⟩,(R u45 Z2306 45),Z3038,(R Z5340 u27 27)⟩,⟨⟨(R u93 Z1293 93),Z7087,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2532 49),Z3320,(R Z5592 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5960 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1850,(R (R Z7686 u24 24) u64 64),Z1850,Z1850⟩,Z2757,Z3797⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6404 u24 24),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,Z2047,Z2888,(R (R Z4542 u32 32) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R Z6712 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2335 45),(R (R Z3075 u44 44) u64 64),(R (R Z5371 u32 32) u96 96)⟩,⟨⟨(R (R Z1408 u92 92) u95 95),(R (R Z7335 u24 24) u75 75),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u49 Z2586 49),Z3399,(R (R (R Z5654 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z6032,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1930,Z7770,Z1930,Z1930⟩,Z2783,Z3854⟩,⟨⟨Z923,(R Z6476 u24 24),Z923,Z923⟩,Z2136,Z2959,(R Z4790 u72 72)⟩,⟨⟨Z1140,(R (R Z6820 u24 24) u68 68),Z1140,Z1140⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3158,(R Z5408 u112 112)⟩,⟨⟨(R u93 Z1535 93),(R Z7390 u75 75),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2626,Z3500,(R (R Z5706 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5738 u32 32) u96 96) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1761,Z7543,Z1761,Z1761⟩,Z2662,Z3644⟩,⟨⟨(R u78 Z290 78),(R Z6184 u74 74),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1976,(R u103 Z2833 103),Z4280⟩,⟨⟨Z979,Z6564,Z979,Z979⟩,(R u108 Z2270 108),Z2996,(R Z4872 u72 72)⟩,⟨⟨Z1228,(R Z7054 u75 75),Z1228,Z1228⟩,(R u113 Z2517 113),Z3292,(R (R (R Z5531 u23 23) u27 27) u63 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5779 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1822,(R (R Z7637 u24 24) u92 92),Z1822,Z1822⟩,(R u113 Z2720 113),Z3758⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6272 u75 75),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u103 Z2025 103),Z2875,(R (R Z4517 u32 32) u96 96)⟩,⟨⟨Z1004,Z6660,Z1004,Z1004⟩,(R u109 Z2315 109),Z3046,(R Z5351 u63 63)⟩,⟨⟨Z1322,(R Z7207 u74 74),Z1322,Z1322⟩,(R u113 Z2552 113),Z3331,(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5980 u68 68),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u108 Z1858 108),(R Z7720 u92 92),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2768,Z3813⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z2057 103),Z2892,(R (R Z4547 u32 32) u96 96)⟩,⟨⟨Z1091,(R (R Z6794 u24 24) u68 68),Z1091,Z1091⟩,(R u109 (R u78 Z2362 78) 109),(R u108 Z3081 108),(R Z5377 u112 112)⟩,⟨⟨(R (R Z1437 u12 12) u27 27),(R (R (R Z7352 u64 64) u75 75) u92 92),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,(R u49 Z2590 49),Z3418,(R (R (R Z5659 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6060 u92 92),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1943,Z7810,Z1943,Z1943⟩,(R (R (R Z2813 u23 23) u39 39) u63 63),Z3861⟩,⟨⟨Z930,(R (R Z6492 u24 24) u64 64),Z930,Z930⟩,(R u108 Z2164 108),Z2973,(R (R (R Z4827 u32 32) u72 72) u96 96)⟩,⟨⟨Z1145,(R (R Z6833 u68 68) u92 92),Z1145,Z1145⟩,(R u49 Z2490 49),(R (R Z3183 u30 30) u61 61),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),Z7495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2640,Z3506,(R (R Z5713 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5742 u32 32) u63 63) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1787 u39 39),Z7559,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2669,Z3651⟩,⟨⟨Z300,(R Z6204 u74 74),Z300,Z300⟩,(R u103 Z2009 103),Z2843,(R Z4312 u63 63)⟩,⟨⟨Z984,Z6584,Z984,Z984⟩,(R u108 (R u76 Z2278 76) 108),Z3026,(R Z4898 u72 72)⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R Z7058 u75 75),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,Z2522,(R Z3312 u96 96),(R (R (R Z5536 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1830,(R Z7646 u24 24),Z1830,Z1830⟩,Z2743,Z3762⟩,⟨⟨Z469,(R Z6288 u75 75),Z469,Z469⟩,(R u103 Z2029 103),Z2879,(R (R Z4527 u32 32) u96 96)⟩,⟨⟨Z1019,Z6676,Z1019,Z1019⟩,(R u109 Z2320 109),Z3050,(R (R Z5358 u27 27) u112 112)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),(R Z7285 u74 74),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2556 113),Z3352,(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5996 u68 68),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u45 Z1879 45),(R (R Z7732 u64 64) u92 92),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2773,Z3824⟩,⟨⟨Z883,Z6440,Z883,Z883⟩,Z2083,(R u113 Z2927 113),(R (R (R Z4552 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R Z6805 u64 64) u68 68),(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,Z2382,Z3089,(R Z5381 u63 63)⟩,⟨⟨(R u93 Z1493 93),(R Z7365 u75 75),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2604 113),Z3428,(R Z5666 u27 27)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6080,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1950,(R Z7842 u64 64),Z1950,Z1950⟩,Z2818,Z3874⟩,⟨⟨Z934,(R Z6512 u92 92),Z934,Z934⟩,(R Z2187 u74 74),Z2983,(R (R (R (R Z4838 u27 27) u32 32) u72 72) u96 96)⟩,⟨⟨Z1177,(R (R Z6847 u64 64) u68 68),Z1177,Z1177⟩,(R u49 Z2500 49),Z3205,(R (R Z5457 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R Z7506 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2646,Z3582,(R (R Z5718 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5746 u32 32) u63 63) u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u103 Z1797 103),(R Z7572 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2675,Z3690⟩,⟨⟨(R u103 Z342 103),(R Z6224 u74 74),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u103 Z2015 103),(R (R Z2865 u24 24) u64 64),(R (R (R Z4377 u23 23) u32 32) u96 96)⟩,⟨⟨Z989,(R Z6600 u64 64),Z989,Z989⟩,(R (R u108 Z2289 108) u112 112),Z3031,Z5318⟩,⟨⟨(R u93 Z1281 93),(R Z7063 u75 75),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2526 49),(R (R Z3316 u96 96) u112 112),(R (R (R Z5540 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5863 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1845,(R Z7665 u24 24),Z1845,Z1845⟩,Z2749,Z3767⟩,⟨⟨(R u15 Z525 15),(R Z6360 u92 92),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2043,Z2883,(R (R (R Z4535 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1037 u92 92),Z6692,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 (R Z2328 u77 77) 109),Z3056,(R (R Z5366 u32 32) u96 96)⟩,⟨⟨(R Z1358 u74 74),(R Z7323 u75 75),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u49 Z2576 49),Z3382,(R Z5633 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6016 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7747 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2777,Z3842⟩,⟨⟨Z907,(R Z6456 u24 24),Z907,Z907⟩,(R u109 Z2116 109),Z2942,Z4668⟩,⟨⟨Z1127,(R Z6812 u68 68),Z1127,Z1127⟩,(R u109 Z2420 109),(R u109 (R u93 Z3141 93) 109),Z5388⟩,⟨⟨(R u93 Z1531 93),(R (R Z7369 u64 64) u75 75),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2614 113),Z3493,(R Z5696 u27 27)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6108 u75 75),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1962,(R Z7852 u64 64),Z1962,Z1962⟩,Z2822,Z3878⟩,⟨⟨(R Z960 u27 27),(R Z6528 u92 92),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2209,Z2988,(R (R (R Z4853 u32 32) u72 72) u96 96)⟩,⟨⟨Z1186,(R (R Z6862 u64 64) u68 68),Z1186,Z1186⟩,(R u113 Z2507 113),Z3209,(R (R Z5461 u32 32) u96 96)⟩,⟨⟨Z1730,(R Z7516 u92 92),Z1730,Z1730⟩,Z2650,Z3620,(R (R Z5722 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5735 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1755,Z7540,Z1755,Z1755⟩,Z2659,Z3639⟩,⟨⟨Z263,(R Z6168 u64 64),Z263,Z263⟩,Z1973,(R u103 Z2830 103),(R (R Z4270 u32 32) u96 96)⟩,⟨⟨Z970,Z6552,Z970,Z970⟩,(R u108 Z2223 108),Z2993,(R (R (R (R Z4858 u32 32) u63 63) u72 72) u96 96)⟩,⟨⟨(R Z1198 u95 95),Z7028,(R Z1198 u95 95),(R Z1198 u95 95)⟩,(R u113 Z2512 113),(R Z3261 u95 95),(R (R (R (R Z5521 u23 23) u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5751 u32 32) u63 63) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1818,Z7625,Z1818,Z1818⟩,Z2680,Z3733⟩,⟨⟨Z360,(R (R Z6252 u75 75) u92 92),Z360,Z360⟩,(R u103 Z2022 103),Z2871,(R (R (R Z4470 u27 27) u32 32) u96 96)⟩,⟨⟨Z998,Z6624,Z998,Z998⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3042,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u93 Z1299 93),(R (R Z7117 u24 24) u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2549 113),Z3325,(R Z5595 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5964 u68 68) u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u108 Z1852 108),(R (R Z7687 u24 24) u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2762,Z3799⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z6408 u92 92),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,Z2048,Z2889,(R (R Z4543 u32 32) u96 96)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6766 u68 68) u75 75),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2337 45),(R (R Z3078 u44 44) u64 64),(R (R (R Z5372 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z7342 u24 24) u64 64) u75 75),(R (R (R Z1409 u75 75) u92 92) u95 95),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,(R u49 Z2587 49),Z3412,(R (R (R Z5656 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨Z147,(R Z6036 u74 74),Z147,Z147⟩,⟨Z1936,(R Z7786 u64 64),Z1936,Z1936⟩,Z2785,Z3855⟩,⟨⟨Z924,(R Z6480 u24 24),Z924,Z924⟩,Z2156,Z2962,(R (R Z4798 u63 63) u72 72)⟩,⟨⟨Z1142,(R (R Z6821 u24 24) u68 68),Z1142,Z1142⟩,(R (R Z2459 u16 16) u64 64),(R (R Z3179 u61 61) u64 64),(R Z5409 u112 112)⟩,⟨⟨(R u93 (R u78 Z1536 78) 93),(R Z7489 u24 24),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2628,Z3501,(R (R Z5708 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5739 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1762,Z7544,Z1762,Z1762⟩,Z2663,Z3645⟩,⟨⟨(R u78 Z291 78),(R (R Z6192 u74 74) u92 92),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u103 Z2004 103),Z2835,Z4288⟩,⟨⟨Z980,(R Z6568 u64 64),Z980,Z980⟩,(R u108 Z2271 108),Z2998,(R Z4873 u72 72)⟩,⟨⟨Z1231,(R Z7055 u75 75),Z1231,Z1231⟩,(R u113 Z2518 113),Z3295,(R (R (R Z5532 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5780 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1824,(R (R Z7640 u24 24) u92 92),Z1824,Z1824⟩,Z2731,Z3759⟩,⟨⟨Z406,(R Z6276 u75 75),Z406,Z406⟩,(R u103 Z2026 103),Z2876,(R (R Z4518 u32 32) u96 96)⟩,⟨⟨Z1005,Z6664,Z1005,Z1005⟩,(R u109 Z2316 109),Z3047,(R Z5353 u27 27)⟩,⟨⟨Z1323,(R (R Z7232 u24 24) u74 74),Z1323,Z1323⟩,(R u113 Z2553 113),Z3333,(R (R (R Z5603 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5984 u24 24) u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u108 Z1861 108),(R (R Z7722 u64 64) u92 92),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2769,Z3818⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6428,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z2059 103),Z2893,(R (R Z4548 u32 32) u96 96)⟩,⟨⟨Z1095,(R (R Z6795 u68 68) u92 92),Z1095,Z1095⟩,(R u109 Z2363 109),Z3083,Z5378⟩,⟨⟨(R u93 Z1485 93),(R Z7353 u75 75),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2591 49),Z3420,(R (R (R Z5660 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6064,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1946,(R Z7816 u64 64),Z1946,Z1946⟩,Z2815,Z3866⟩,⟨⟨Z931,(R Z6496 u92 92),Z931,Z931⟩,(R u108 Z2165 108),Z2976,(R Z4831 u72 72)⟩,⟨⟨Z1146,(R (R Z6836 u68 68) u92 92),Z1146,Z1146⟩,(R u49 Z2492 49),Z3195,(R (R (R Z5443 u27 27) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z7500 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2642,Z3528,(R (R Z5714 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1788 u39 39),(R Z7565 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2671,Z3672⟩,⟨⟨(R u15 Z302 15),(R Z6212 u74 74),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u103 Z2010 103),Z2846,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨Z985,Z6588,Z985,Z985⟩,(R u108 (R u76 Z2283 76) 108),Z3028,(R Z4901 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z7059 u75 75),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u49 Z2523 49),(R (R Z3313 u96 96) u112 112),(R (R (R (R Z5537 u23 23) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5816 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1831,(R Z7654 u24 24),Z1831,Z1831⟩,Z2746,Z3763⟩,⟨⟨Z479,(R (R Z6292 u64 64) u75 75),Z479,Z479⟩,Z2030,Z2880,(R (R Z4528 u32 32) u96 96)⟩,⟨⟨Z1022,Z6680,Z1022,Z1022⟩,(R u109 Z2322 109),Z3051,(R Z5360 u27 27)⟩,⟨⟨(R Z1355 u92 92),(R (R Z7291 u64 64) u74 74),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2557 113),Z3355,(R (R (R Z5607 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6000 u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7733,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2774,Z3825⟩,⟨⟨Z894,Z6444,Z894,Z894⟩,(R u45 Z2084 45),(R u113 Z2928 113),Z4556⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R (R Z6806 u24 24) u68 68),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u45 Z2383 45),(R u108 Z3090 108),Z5383⟩,⟨⟨(R u93 Z1495 93),(R Z7366 u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2605 113),Z3430,(R Z5668 u27 27)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z6084,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1951,Z7844,Z1951,Z1951⟩,(R u103 Z2819 103),Z3875⟩,⟨⟨Z936,(R Z6516 u92 92),Z936,Z936⟩,Z2189,Z2984,(R (R (R Z4849 u32 32) u72 72) u96 96)⟩,⟨⟨Z1180,(R Z6848 u68 68),Z1180,Z1180⟩,(R u49 Z2502 49),Z3206,(R (R Z5458 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z7509 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2647,Z3585,(R (R Z5719 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5747 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u103 Z1808 103),(R (R Z7577 u24 24) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2676,Z3691⟩,⟨⟨(R u103 Z345 103),(R Z6228 u74 74),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u103 Z2016 103),(R (R Z2866 u24 24) u64 64),(R (R (R Z4378 u23 23) u32 32) u96 96)⟩,⟨⟨Z991,Z6608,Z991,Z991⟩,(R u45 Z2297 45),Z3032,(R (R (R Z5329 u23 23) u32 32) u96 96)⟩,⟨⟨(R u93 Z1286 93),(R Z7064 u75 75),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2528 49),Z3317,(R (R (R (R Z5541 u23 23) u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5866 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u108 Z1846 108),(R (R Z7666 u24 24) u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2750,Z3774⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z6380,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,Z2044,Z2884,(R (R (R Z4536 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6700 u64 64),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u45 Z2330 45),Z3061,(R (R (R Z5368 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R Z7324 u75 75),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2577 49),Z3385,(R Z5644 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6020 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7758 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2778,Z3845⟩,⟨⟨Z920,(R Z6460 u24 24),Z920,Z920⟩,(R u109 Z2121 109),Z2946,(R (R Z4787 u27 27) u72 72)⟩,⟨⟨Z1131,(R (R Z6817 u64 64) u68 68),Z1131,Z1131⟩,(R u109 (R u103 Z2422 103) 109),(R u109 (R u93 Z3147 93) 109),(R Z5389 u63 63)⟩,⟨⟨(R u93 (R u78 Z1532 78) 93),(R Z7371 u75 75),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2615 113),Z3495,(R (R (R Z5701 u27 27) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1963,(R u103 Z2823 103),Z3881⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z6532 u64 64) u92 92),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R Z2210 u44 44),Z2989,(R (R (R (R Z4854 u32 32) u72 72) u96 96) u112 112)⟩,⟨⟨Z1190,(R (R Z6873 u64 64) u68 68),Z1190,Z1190⟩,(R u113 Z2508 113),Z3242,(R (R Z5462 u32 32) u96 96)⟩,⟨⟨Z1735,(R Z7519 u92 92),Z1735,Z1735⟩,Z2651,Z3632,(R (R Z5723 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5736 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1759,Z7541,Z1759,Z1759⟩,Z2660,Z3641⟩,⟨⟨(R u78 Z281 78),(R (R Z6172 u74 74) u75 75),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1974,Z2831,Z4276⟩,⟨⟨Z971,Z6556,Z971,Z971⟩,Z2229,Z2994,(R Z4859 u72 72)⟩,⟨⟨(R Z1199 u95 95),Z7029,(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u113 Z2514 113),(R Z3263 u95 95),(R (R Z5522 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5752 u32 32) u63 63) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1819,(R (R Z7633 u24 24) u92 92),Z1819,Z1819⟩,(R u49 Z2682 49),Z3735⟩,⟨⟨Z366,(R Z6256 u75 75),Z366,Z366⟩,(R u103 Z2023 103),Z2873,(R (R (R Z4472 u27 27) u32 32) u96 96)⟩,⟨⟨Z999,(R Z6628 u64 64),Z999,Z999⟩,(R u109 Z2313 109),Z3043,Z5342⟩,⟨⟨Z1307,Z7165,Z1307,Z1307⟩,(R u113 Z2550 113),Z3326,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5968 u68 68) u75 75),Z88,Z88⟩,⟨(R u108 Z1855 108),(R Z7702 u92 92),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2763,Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6412,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2050,Z2890,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6770 u68 68) u75 75),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2360 109),Z3079,Z5373⟩,⟨⟨(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R Z7344 u75 75) u92 92),(R (R (R Z1411 u75 75) u92 92) u95 95),(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,(R u49 Z2588 49),Z3413,(R (R (R Z5657 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨Z148,Z6052,Z148,Z148⟩,⟨Z1937,Z7789,Z1937,Z1937⟩,Z2787,Z3857⟩,⟨⟨Z926,(R Z6484 u24 24),Z926,Z926⟩,(R Z2157 u44 44),Z2965,(R (R (R Z4802 u32 32) u72 72) u96 96)⟩,⟨⟨Z1143,(R (R Z6823 u24 24) u68 68),Z1143,Z1143⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64),Z5412⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7490 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2633,Z3503,(R (R Z5711 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5740 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1763,(R Z7545 u64 64),Z1763,Z1763⟩,Z2665,Z3647⟩,⟨⟨(R u78 Z293 78),(R Z6196 u74 74),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u103 Z2007 103),Z2840,Z4300⟩,⟨⟨Z982,Z6572,Z982,Z982⟩,(R u108 (R u76 Z2272 76) 108),Z2999,(R Z4886 u72 72)⟩,⟨⟨Z1234,(R (R Z7056 u24 24) u75 75),Z1234,Z1234⟩,(R u113 Z2519 113),Z3301,(R (R (R Z5533 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z5800,Z35,Z35⟩,⟨Z1825,(R (R (R Z7642 u24 24) u64 64) u92 92),Z1825,Z1825⟩,Z2734,Z3760⟩,⟨⟨(R u1 Z408 1),(R Z6280 u75 75),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u103 Z2027 103),Z2877,(R (R Z4519 u32 32) u96 96)⟩,⟨⟨Z1009,Z6668,Z1009,Z1009⟩,(R u109 Z2318 109),Z3048,(R Z5356 u27 27)⟩,⟨⟨Z1327,(R Z7266 u74 74),Z1327,Z1327⟩,(R u113 Z2554 113),Z3335,(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5988 u68 68) u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1867 u68 68),(R Z7725 u92 92),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2771,Z3820⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6432,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z2062 103),(R u49 Z2895 49),(R (R (R Z4550 u32 32) u63 63) u96 96)⟩,⟨⟨Z1114,(R Z6798 u68 68),Z1114,Z1114⟩,(R u109 (R u78 Z2364 78) 109),(R u108 Z3084 108),Z5379⟩,⟨⟨(R u93 Z1486 93),(R Z7362 u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2602 113),Z3422,(R (R (R Z5661 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,Z6068,Z164,Z164⟩,⟨Z1947,Z7835,Z1947,Z1947⟩,(R u103 Z2816 103),Z3868⟩,⟨⟨Z932,(R Z6500 u92 92),Z932,Z932⟩,(R u108 Z2173 108),Z2978,(R Z4835 u72 72)⟩,⟨⟨Z1147,(R (R (R Z6838 u64 64) u68 68) u92 92),Z1147,Z1147⟩,(R u49 Z2495 49),Z3196,(R (R Z5454 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7501 u24 24) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2644,Z3531,(R (R Z5715 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5744 u32 32) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1789,(R (R Z7567 u24 24) u92 92),Z1789,Z1789⟩,Z2672,Z3675⟩,⟨⟨(R u15 Z305 15),(R Z6216 u74 74),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u103 Z2012 103),Z2852,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨Z986,Z6592,Z986,Z986⟩,(R u108 (R u76 Z2284 76) 108),Z3029,(R (R Z5316 u32 32) u96 96)⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R Z7060 u75 75),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,(R u49 Z2524 49),(R (R Z3314 u96 96) u112 112),(R (R (R Z5538 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5844 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1834,(R (R Z7659 u24 24) u64 64),Z1834,Z1834⟩,Z2747,Z3764⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z6352,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,Z2041,Z2881,(R (R Z4531 u32 32) u96 96)⟩,⟨⟨Z1028,Z6684,Z1028,Z1028⟩,(R u109 Z2323 109),Z3052,(R (R Z5362 u27 27) u63 63)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R Z7311 u75 75),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u113 Z2558 113),Z3357,Z5611⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6008 u68 68),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u109 Z1905 109),(R Z7740 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2775,Z3829⟩,⟨⟨Z901,(R Z6448 u64 64),Z901,Z901⟩,(R u109 Z2110 109),(R u113 Z2933 113),Z4608⟩,⟨⟨Z1122,(R (R Z6807 u68 68) u92 92),Z1122,Z1122⟩,(R u45 (R u15 Z2386 15) 45),(R u108 Z3092 108),Z5386⟩,⟨⟨(R u93 Z1497 93),(R Z7367 u75 75),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2612 113),Z3488,(R Z5669 u27 27)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6092,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1954,Z7846,Z1954,Z1954⟩,Z2820,Z3876⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z6520 u92 92),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2205,Z2985,(R (R (R Z4850 u32 32) u72 72) u96 96)⟩,⟨⟨Z1181,(R (R Z6855 u64 64) u68 68),Z1181,Z1181⟩,(R u49 Z2505 49),Z3207,(R (R (R Z5459 u32 32) u96 96) u112 112)⟩,⟨⟨Z1712,(R (R Z7511 u24 24) u64 64),Z1712,Z1712⟩,Z2648,Z3586,(R (R (R Z5720 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5748 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u103 Z1809 103),(R Z7582 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2677,Z3708⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z6232 u64 64) u74 74),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R u103 Z2019 103),Z2867,(R (R (R Z4379 u23 23) u32 32) u96 96)⟩,⟨⟨Z992,Z6612,Z992,Z992⟩,(R u45 Z2299 45),Z3034,(R Z5330 u23 23)⟩,⟨⟨(R u93 Z1287 93),(R Z7065 u75 75),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2530 49),Z3318,(R Z5581 u23 23)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5868 u63 63) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1847,(R (R Z7677 u24 24) u64 64),Z1847,Z1847⟩,Z2754,Z3793⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6392,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z2045,Z2885,(R (R Z4538 u32 32) u96 96)⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z6704,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,(R u45 Z2331 45),Z3067,(R (R Z5369 u32 32) u96 96)⟩,⟨⟨Z1401,(R (R Z7333 u24 24) u75 75),Z1401,Z1401⟩,(R u49 Z2578 49),Z3393,(R Z5645 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6024 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1924,Z7761,Z1924,Z1924⟩,Z2781,Z3849⟩,⟨⟨Z921,(R Z6464 u24 24),Z921,Z921⟩,(R u109 Z2122 109),Z2953,(R (R (R Z4788 u32 32) u72 72) u96 96)⟩,⟨⟨Z1133,(R (R (R Z6818 u24 24) u68 68) u92 92),Z1133,Z1133⟩,(R (R Z2456 u44 44) u64 64),(R u109 (R u93 Z3150 93) 109),Z5399⟩,⟨⟨(R u93 Z1533 93),(R (R Z7376 u64 64) u75 75),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2616 113),Z3496,(R Z5702 u27 27)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6124 u24 24),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1969,(R u103 Z2827 103),(R (R (R Z4006 u32 32) u72 72) u96 96)⟩,⟨⟨Z967,Z6536,Z967,Z967⟩,(R u108 Z2217 108),Z2990,(R (R (R Z4855 u32 32) u72 72) u96 96)⟩,⟨⟨Z1193,(R Z6876 u68 68),Z1193,Z1193⟩,(R u113 Z2509 113),Z3258,(R (R (R Z5463 u32 32) u63 63) u96 96)⟩,⟨⟨Z1736,(R (R Z7521 u64 64) u92 92),Z1736,Z1736⟩,Z2652,Z3633,(R (R (R Z5724 u32 32) u63 63) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5737 u32 32) u63 63) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1760,Z7542,Z1760,Z1760⟩,Z2661,Z3642⟩,⟨⟨(R u78 Z282 78),(R Z6180 u74 74),(R u78 Z282 78),(R u78 Z282 78)⟩,Z1975,(R u103 Z2832 103),Z4277⟩,⟨⟨Z972,Z6560,Z972,Z972⟩,(R Z2241 u75 75),Z2995,(R Z4864 u72 72)⟩,⟨⟨(R Z1200 u95 95),(R Z7035 u64 64),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u113 Z2515 113),Z3291,(R (R Z5526 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1821,(R (R Z7635 u24 24) u92 92),Z1821,Z1821⟩,(R u113 Z2708 113),Z3756⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6260 u75 75),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u103 Z2024 103),Z2874,(R (R Z4512 u27 27) u63 63)⟩,⟨⟨Z1003,Z6656,Z1003,Z1003⟩,(R u109 Z2314 109),Z3044,Z5345⟩,⟨⟨Z1321,(R (R Z7180 u74 74) u75 75),Z1321,Z1321⟩,(R u113 Z2551 113),Z3328,(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5976 u68 68),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1856,(R (R Z7704 u64 64) u92 92),Z1856,Z1856⟩,Z2764,Z3810⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6416,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2053 u39 39),Z2891,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨(R u93 Z1083 93),(R Z6793 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2361 109),Z3080,Z5375⟩,⟨⟨Z1428,(R (R Z7345 u75 75) u92 92),Z1428,Z1428⟩,(R u49 Z2589 49),Z3417,(R (R (R (R Z5658 u27 27) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z6056 u24 24),Z160,Z160⟩,⟨Z1940,(R Z7807 u64 64),Z1940,Z1940⟩,(R (R Z2810 u23 23) u39 39),Z3860⟩,⟨⟨Z927,(R Z6488 u24 24),Z927,Z927⟩,(R Z2159 u44 44),Z2970,(R (R (R (R Z4815 u23 23) u32 32) u72 72) u96 96)⟩,⟨⟨Z1144,(R (R (R Z6828 u24 24) u64 64) u68 68),Z1144,Z1144⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z5420 u23 23) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z7493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2639,Z3505,(R (R (R Z5712 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5741 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1765,(R Z7556 u64 64),Z1765,Z1765⟩,Z2667,Z3649⟩,⟨⟨(R Z296 u72 72),(R Z6200 u74 74),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u103 Z2008 103),Z2841,Z4304⟩,⟨⟨Z983,Z6580,Z983,Z983⟩,(R u108 (R u76 Z2277 76) 108),(R Z3023 u27 27),(R Z4887 u72 72)⟩,⟨⟨Z1240,(R (R Z7057 u75 75) u92 92),Z1240,Z1240⟩,(R u113 Z2521 113),(R Z3311 u112 112),(R (R (R Z5535 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5801 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1828,(R Z7643 u24 24),Z1828,Z1828⟩,Z2742,Z3761⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R Z6284 u75 75),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,(R u103 Z2028 103),Z2878,(R (R Z4520 u32 32) u96 96)⟩,⟨⟨Z1016,(R Z6672 u64 64),Z1016,Z1016⟩,(R u109 Z2319 109),Z3049,(R Z5357 u27 27)⟩,⟨⟨Z1342,(R (R Z7271 u64 64) u74 74),Z1342,Z1342⟩,(R u113 Z2555 113),Z3351,(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5992 u68 68),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1871,(R (R Z7731 u64 64) u92 92),Z1871,Z1871⟩,Z2772,Z3823⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6436,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2082 u72 72) u112 112),(R u113 Z2921 113),(R (R (R Z4551 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),(R Z6800 u68 68),(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,(R u109 (R u78 Z2365 78) 109),(R u108 Z3086 108),Z5380⟩,⟨⟨(R u93 Z1488 93),(R Z7364 u75 75),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2603 113),Z3427,(R (R (R (R Z5662 u27 27) u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6072,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1948,(R Z7841 u64 64),Z1948,Z1948⟩,Z2817,Z3873⟩,⟨⟨Z933,(R Z6504 u92 92),Z933,Z933⟩,(R u108 Z2176 108),Z2979,(R Z4836 u72 72)⟩,⟨⟨Z1175,(R Z6840 u68 68),Z1175,Z1175⟩,(R u49 Z2498 49),Z3198,(R (R Z5455 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z7504 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2645,Z3581,(R (R (R Z5716 u32 32) u63 63) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5745 u32 32) u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u103 Z1796 103),(R Z7570 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2673,Z3689⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z6220 u74 74),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u103 Z2013 103),(R (R Z2864 u24 24) u64 64),(R (R Z4375 u23 23) u27 27)⟩,⟨⟨Z988,Z6596,Z988,Z988⟩,(R u108 (R u76 Z2288 76) 108),Z3030,Z5317⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R Z7062 u75 75),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u49 Z2525 49),(R (R Z3315 u96 96) u112 112),(R (R (R Z5539 u23 23) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5845 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1837,(R Z7661 u24 24),Z1837,Z1837⟩,Z2748,Z3765⟩,⟨⟨(R Z483 u12 12),(R Z6356 u24 24),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2042,Z2882,(R (R (R Z4534 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z6688 u64 64),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,(R u109 Z2325 109),Z3054,(R (R Z5363 u32 32) u96 96)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R Z7312 u75 75),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,Z2575,Z3359,(R Z5624 u63 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6012 u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u109 Z1906 109),Z7742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2776,Z3830⟩,⟨⟨Z906,(R (R Z6452 u24 24) u92 92),Z906,Z906⟩,(R u109 Z2115 109),(R u113 Z2934 113),(R Z4620 u63 63)⟩,⟨⟨Z1124,(R Z6809 u68 68),Z1124,Z1124⟩,(R u109 (R u103 Z2419 103) 109),(R u108 Z3095 108),Z5387⟩,⟨⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R Z7368 u75 75),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,(R u113 Z2613 113),Z3489,(R (R Z5692 u27 27) u63 63)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6100 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1961,(R Z7848 u64 64),Z1961,Z1961⟩,(R u103 Z2821 103),Z3877⟩,⟨⟨(R Z959 u23 23),(R Z6524 u92 92),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2208,Z2987,(R (R (R Z4852 u32 32) u72 72) u96 96)⟩,⟨⟨Z1184,(R Z6857 u68 68),Z1184,Z1184⟩,(R u113 Z2506 113),Z3208,(R (R Z5460 u32 32) u96 96)⟩,⟨⟨Z1723,(R Z7514 u92 92),Z1723,Z1723⟩,Z2649,Z3613,(R (R Z5721 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5749 u32 32) u63 63) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u103 Z1810 103),(R (R Z7587 u64 64) u92 92),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2678,Z3710⟩,⟨⟨Z354,(R Z6244 u75 75),Z354,Z354⟩,(R u103 Z2020 103),Z2868,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z993,Z6616,Z993,Z993⟩,(R u45 Z2303 45),Z3037,(R (R Z5339 u23 23) u63 63)⟩,⟨⟨(R u93 Z1292 93),(R Z7066 u75 75),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2531 49),Z3319,(R (R (R Z5587 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5956 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u108 Z1849 108),(R Z7680 u24 24),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2755,Z3794⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z6400 u64 64),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z2046,Z2886,(R (R Z4539 u32 32) u96 96)⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z6708 u64 64),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,(R u45 Z2332 45),(R (R Z3073 u44 44) u64 64),(R (R Z5370 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R Z7334 u24 24) u75 75),(R (R (R Z1407 u75 75) u92 92) u95 95),(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,(R u49 Z2579 49),Z3395,(R (R (R Z5653 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6028 u64 64) u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1925,(R Z7767 u64 64),Z1925,Z1925⟩,Z2782,Z3852⟩,⟨⟨Z922,(R Z6472 u24 24),Z922,Z922⟩,Z2133,Z2958,(R Z4789 u72 72)⟩,⟨⟨Z1134,(R (R Z6819 u24 24) u68 68),Z1134,Z1134⟩,(R (R Z2457 u16 16) u44 44),(R u109 (R u93 Z3151 93) 109),Z5401⟩,⟨⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7387 u64 64) u75 75),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2617 113),Z3498,(R (R Z5704 u27 27) u63 63)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6148,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1971,Z2828,(R (R (R Z4007 u32 32) u72 72) u96 96)⟩,⟨⟨Z968,Z6540,Z968,Z968⟩,(R u108 Z2218 108),Z2991,(R (R (R Z4856 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z1195 u95 95),(R (R Z6882 u64 64) u68 68),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R u113 Z2510 113),(R Z3259 u95 95),(R (R (R Z5510 u23 23) u32 32) u96 96)⟩,⟨⟨Z1749,Z7523,Z1749,Z1749⟩,Z2653,Z3635,(R (R Z5732 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20303 ok20303)
