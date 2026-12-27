import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s37994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 9445624756539425865742) (lf 57349)) (node (lf 8117414155484147122316) (lf 117660831105064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013063) (lf 1135023662652096552) (lf 119311039013063) (lf 119311039013063)) (node (lf 1153045214564909264) (lf 747687708499165220) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1122313) (lf 3162407) (lf 8781532974780047196196) (lf 1122313)) (node (lf 31338833158153) (lf 963882476215304259) (lf 31338833158153) (lf 31338833158153)) (node (lf 5033746447) (lf 8265105215404137693238) (lf 5033746447) (lf 5033746447)) (node (lf 16577781959) (lf 1071957876786708536) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3244369) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 139648178307096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105553) (lf 1153040260453302299) (lf 2105553) (lf 2105553))) (node (node (lf 100615985488007) (lf 3375485) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 8265096193911231774748) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 972862741193359374) (lf 1826971) (lf 1826971)) (node (lf 17249001717) (lf 9445561702846107680776) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1204363) (lf 3260675) (lf 7969732111551181389844) (lf 1204363)) (node (lf 6509813789) (lf 123151745310764) (lf 6509813789) (lf 6509813789)) (node (lf 8560262142083443769540) (lf 13690830892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876131) (lf 972867689868099620) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3440943) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1144052852273938499) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206729) (lf 138552693194836) (lf 15101206729) (lf 15101206729)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3178841) (lf 9445777909713082318918) (lf 46732801187861)) (node (lf 105015777091735) (lf 711654505716105244) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1071941932593037320) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300565) (lf 1099008059235991579) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5972893719) (lf 3342721) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 123155906297886) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 1130494775867523092) (lf 6241755165) (lf 6241755165)) (node (lf 17248887001) (lf 9445372553860781031436) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 8781623037976501747732) (lf 9463472261)) (node (lf 29140078370853) (lf 918834384642531382) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140421) (lf 14362001454) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693637) (lf 882796796832153638) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474035109892) (lf 3309881) (lf 8560118003799113007142) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 83565971046424) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 1135024767264325718) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980484331) (lf 1130531063107223622) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136316053) (lf 3490145) (lf 9445804941206451241048) (lf 117110136316053)) (node (lf 31339772813337) (lf 963856087935975452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054346960920) (lf 1130511268005314572) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16980549813) (lf 1153059509825962102) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280507029) (lf 10469269532) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412128261) (lf 12080021544) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 9002947933666353479692) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 7674593222366639472676) (lf 1543626759)) (node (lf 56628540203047) (lf 14362001475) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 954873084245606452) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 3211591) (lf 8707908129171172032550) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 109961363701784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 138005084799003) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040960233) (lf 1130533262801600592) (lf 16040960233) (lf 16040960233))) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272217) (lf 1153059502712422412) (lf 15101272217) (lf 15101272217)) (node (lf 13798732086116386258998) (lf 7674584199774221926408) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 253979) (lf 954849988058832926) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 15033172008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338137) (lf 1130517865746268182) (lf 6510338137) (lf 6510338137)) (node (lf 9445872513899808129212) (lf 8560027918612425900046) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548871) (lf 17249067261) (lf 8781623034677966864398) (lf 548871)) (node (lf 4228112399) (lf 139646432772131) (lf 4228112399) (lf 4228112399)) (node (lf 119310502125705) (lf 1135030259721961512) (lf 119310502125705) (lf 119310502125705)) (node (lf 827459) (lf 828752499644497956) (lf 827459) (lf 827459))) (node (node (lf 1188972292462395396) (lf 3326247) (lf 8707755005684329529380) (lf 1188972292462395396)) (node (lf 10920724715757726105608) (lf 1144026463994478659) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12322920488879407054918) (lf 14228717652) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 197919140266084) (lf 1153022670079524920) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5570453523) (lf 3375445) (lf 7969885260326791331908) (lf 5570453523)) (node (lf 65424767508531) (lf 1008916277895102488) (lf 65424767508531) (lf 65424767508531)) (node (lf 65427317907527) (lf 891787497707888648) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986896979) (lf 1062977065811017832) (lf 7986896979) (lf 7986896979))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 918821190502776862) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130533258372415502) (lf 2056395) (lf 2056395)) (node (lf 17249001705) (lf 8707800026287440527368) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 9076536755975767752724) (lf 7158066364012550996100)) (node (lf 1297089471254331416) (lf 1597486) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8560262142083443769480) (lf 16912449580) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892515) (lf 1130531060825522212) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3375413) (lf 8707908128071660404772) (lf 11476770955)) (node (lf 61026049777679) (lf 7526974227183351070744) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 15906726059) (lf 1130537660042870852) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 3342681) (lf 8707836094666878156880) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 85764994301980) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 1108015261108060268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1677893641) (lf 83567380381720) (lf 1677893641) (lf 1677893641)) (node (lf 17114325151) (lf 7896161313535881281566) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 891794098334777364) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913527000) (lf 7305649320498383061004) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 125906229436549) (lf 1135007169977540662) (lf 125906229436549) (lf 125906229436549)) (node (lf 59929625468997) (lf 123158724870190) (lf 59929625468997) (lf 59929625468997)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3473723) (lf 7305793449980110340134) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 109961363652632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980484301) (lf 1130534361642156102) (lf 16980484301) (lf 16980484301))) (node (node (lf 6641530511650192507012) (lf 3260771) (lf 9076870070726705397868) (lf 6641530511650192507012)) (node (lf 1405154423445192728) (lf 918820090991198236) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709622509769) (lf 972862741059141644) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461525) (lf 8707502788712033533960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 918823944650850332) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565910645915652) (lf 1008905279020367912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6376054815) (lf 1130537656821645332) (lf 6376054815) (lf 6376054815)) (node (lf 70926889558125) (lf 9445777877827245113356) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764917767) (lf 3359007) (lf 8781397866791225835556) (lf 4764917767)) (node (lf 127005875298439) (lf 15033172035) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707800064226900869260) (lf 9298077846437966217268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927751) (lf 1153059504457252902) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722761) (lf 3375437) (lf 9445795906519405789222) (lf 9597722761)) (node (lf 101716973740181) (lf 900818891721572376) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040927441) (lf 1130538760359821392) (lf 16040927441) (lf 16040927441))) (node (node (lf 84023517546408279848181766) (lf 3195253) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548443) (lf 138548935098396) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 738668412469018638) (lf 761883) (lf 761883)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 5839052807) (lf 116561655005224) (lf 5839052807) (lf 5839052807)) (node (lf 70925010280529) (lf 1130531059885998102) (lf 70925010280529) (lf 70925010280529)) (node (lf 69826975227999) (lf 9076536752677232869390) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1138821) (lf 17249067233) (lf 9076861011850404134926) (lf 1138821)) (node (lf 122606218043535) (lf 548908) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455598217) (lf 376876) (lf 114912455598217) (lf 114912455598217)) (node (lf 843811) (lf 891802890870751259) (lf 843811) (lf 843811))) (node (node (lf 10268778631) (lf 3375405) (lf 7969930278730879074340) (lf 10268778631)) (node (lf 7181033515) (lf 1008922871206674499) (lf 7181033515) (lf 7181033515)) (node (lf 1712209) (lf 17047289982) (lf 1712209) (lf 1712209)) (node (lf 197919140266024) (lf 1130512371275055172) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 12013723795) (lf 3490133) (lf 9445669822222513602628) (lf 12013723795)) (node (lf 30239992635415) (lf 8265060162915189489688) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1130517864806744072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1099005862830047336) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 10603577374) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 1130537656418992142) (lf 6510321749) (lf 6510321749)) (node (lf 16577798329) (lf 9445705818034183798792) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7969741118750436147220) (lf 2483101701)) (node (lf 319523) (lf 109963243708468) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 1008918473160097836) (lf 7181279307) (lf 7181279307)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3506485) (lf 8781713118765142343716) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 6641539518842936737816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309199059) (lf 954875284611039308) (lf 16309199059) (lf 16309199059)) (node (lf 1941613) (lf 1153029267149291588) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 3473755) (lf 8781713142954398154832) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 954848888546983964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1130481581190922252) (lf 1777753) (lf 1777753)) (node (lf 13724936101521842143284) (lf 1130537662861443182) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 48929945329673) (lf 13087473688) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 360488) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 936830094608564244) (lf 14832803997) (lf 14832803997)) (node (lf 1153056760108089528) (lf 8707601870102859120652) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 7969822184643240591382) (lf 13221666949)) (node (lf 1026919682161262724) (lf 1638595) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947084) (lf 13423247412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 3547567) (lf 7969930279830390702118) (lf 112710479093893)) (node (lf 64325255864371) (lf 1008889885857480728) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 9371909871923351961676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523735147) (lf 1153030364848939078) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957683957892) (lf 3211625) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 900818891990007836) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 1062934733606715404) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 89620801191966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342661) (lf 954863182198259752) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 1153059503249293332) (lf 15101321431) (lf 15101321431)) (node (lf 114852675792889672658419772) (lf 6051198666989325418510) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 7674674287159932289060) (lf 11208302727)) (node (lf 1035927981061849222) (lf 16913031292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432455) (lf 117659958689846) (lf 5436432455) (lf 5436432455)) (node (lf 6912794663) (lf 936849887965347896) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026924169) (lf 3490125) (lf 9445624779629170049080) (lf 14026924169)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 1130484879457419272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1958097) (lf 1044953871208480856) (lf 1958097) (lf 1958097))) (node (node (lf 87421443301511) (lf 3211639) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564827) (lf 963880281889751068) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1130504671069667342) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 7969741112153366380552) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129237020685) (lf 548904) (lf 51129237020685) (lf 51129237020685)) (node (lf 963880284776317062) (lf 139651399532584) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106390194929471084095537232) (lf 1098963531296833558) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711704186097745982) (lf 8707610878401625505806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 6125057704176870785044) (lf 1138823)) (node (lf 999903581552459926) (lf 116553870237740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107668971721) (lf 12080021548) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892581) (lf 936838887815544859) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3506477) (lf 9002947946860493013028) (lf 13490004101)) (node (lf 59926403915789) (lf 1144031961552699427) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 138552156323916) (lf 14027432137) (lf 14027432137)) (node (lf 15638257865) (lf 972885282054144068) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122323) (lf 3424599) (lf 9076861041537218084932) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 9371900836136794882072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1044920334828765192) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1153049058358591592) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 3506559) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309039) (lf 13423067166) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1130485979774369812) (lf 6241820749) (lf 6241820749)) (node (lf 17248985273) (lf 9076861008551869251592) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 9445561709443177447444) (lf 4630618117)) (node (lf 1368227) (lf 1008905279020490804) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 12214255662) (lf 1679437) (lf 1679437)) (node (lf 7852597349) (lf 1153011673151266852) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217674763) (lf 3506487) (lf 9076870031144286797860) (lf 42334217674763)) (node (lf 7717953587) (lf 7822131139562495524888) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 1144026468960944204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792429613) (lf 972886377069330459) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3375457) (lf 8781695132953935151192) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 10469343260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 747682759690207244) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664576213) (lf 1130538762775740532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155865) (lf 1008895936929988632) (lf 5973155865) (lf 5973155865)) (node (lf 1663171) (lf 123151745122344) (lf 1663171) (lf 1663171)) (node (lf 9298167940976408625308) (lf 1044920335634071572) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040507) (lf 9445561705045130936332) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 9445705825730765193238) (lf 1006706695)) (node (lf 25841275035655) (lf 14228414548) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239499) (lf 3260741) (lf 9445669805729839185958) (lf 3154239499)) (node (lf 64325255864341) (lf 10200907800) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 137997836312584) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735087) (lf 1130522267685158992) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830836387863) (lf 3342697) (lf 47830836387863) (lf 47830836387863)) (node (lf 516123) (lf 7896026204447548293148) (lf 516123) (lf 516123)) (node (lf 14564368585) (lf 1130537656284774412) (lf 14564368585) (lf 14564368585)) (node (lf 69826975162423) (lf 9002677715489687502856) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 972878684850667656) (lf 10940039198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111747289221) (lf 1638440) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 882790749182656534) (lf 14967038111) (lf 14967038111)) (node (lf 139104664395965) (lf 7231862345302922264590) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 8781478931584518651940) (lf 13355835527)) (node (lf 57727112241189) (lf 112163609403468) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436399631) (lf 963880283634581558) (lf 5436399631) (lf 5436399631)) (node (lf 15638257831) (lf 1044936279022436408) (lf 15638257831) (lf 15638257831))) (node (node (lf 1712269) (lf 3440975) (lf 9445705844422462865464) (lf 1712269)) (node (lf 134702322458773) (lf 116558433779736) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105581) (lf 1130534362850115672) (lf 2105581) (lf 2105581))) (node (node (lf 118207768879239) (lf 3342711) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 7896125283639350624284) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 7674674271766769500168) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 846763051944411276) (lf 13423370280) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912455614661) (lf 1135019264605519912) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005191888) (lf 1153003976569085974) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099734106334) (lf 8707691943194918322190) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 7969930266636251168782) (lf 155653)) (node (lf 1302559) (lf 123151745089571) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 1144030862041055272) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214430691536) (lf 1130494776941264932) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 22541666164743) (lf 3211559) (lf 7674737337554715590692) (lf 22541666164743)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449698319) (lf 9298167919530025418806) (lf 7449698319) (lf 7449698319)) (node (lf 16577781927) (lf 1130534360702631992) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3342673) (lf 9445795916415010439224) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 918844285347528728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 882780298318929928) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153052362330144976) (lf 1153040262265569368) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118208171532423) (lf 3391869) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1044920335231418382) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 7305793433487435923464) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8560027921910960783380) (lf 1335435)) (node (lf 6509813785) (lf 139646432993324) (lf 6509813785) (lf 6509813785)) (node (lf 7969930299079227113608) (lf 14227767340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 972867687720615972) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3457327) (lf 8781623046772594769956) (lf 2885787659)) (node (lf 11068532865973856010252) (lf 702645107438092312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1712329) (lf 139652204838996) (lf 1712329) (lf 1712329)) (node (lf 109412288176133265261412394) (lf 1130533261996294212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83417800140907063963435012) (lf 3211609) (lf 9076861042636729712710) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300533) (lf 1099008061853302892) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31337759301641) (lf 734172511369134104) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341855) (lf 138549069316126) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1130504671472320532) (lf 8389369885) (lf 8389369885)) (node (lf 17248886969) (lf 7674512144379207122956) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 9076861015148939018260) (lf 10000343173)) (node (lf 55528357437477) (lf 954863182198366262) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162629) (lf 15033172014) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121271134789636) (lf 3359035) (lf 8707691956389057855526) (lf 9887797121271134789636)) (node (lf 16308936883) (lf 810731499300388888) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1135030264822464608) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906726093) (lf 1062958374113345606) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626117) (lf 3514795) (lf 8781713156148537688168) (lf 99516339626117)) (node (lf 31339772715033) (lf 819740897712652316) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441764553) (lf 1130512367516958732) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547861) (lf 6051171642093026263048) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 10940022812) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940565911115702338) (lf 109963242799144) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6510338079) (lf 1071938082556829716) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 9445669791436188024844) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 7969741127546529169444) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 963880283500363828) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986815079) (lf 1130538757541249062) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3260743) (lf 9445777892120896274470) (lf 10671480971)) (node (lf 93091568025196665124454420) (lf 954846689523777560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307415701) (lf 138005219033115) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040960209) (lf 1071971070926241872) (lf 16040960209) (lf 16040960209))) (node (node (lf 84022336846697872777953286) (lf 3244397) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 698139315632504846) (lf 14564270233) (lf 14564270233)) (node (lf 13798700558169410289718) (lf 7969732104954111623176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286299) (lf 963857187447529502) (lf 1286299) (lf 1286299)) (node (lf 8412670172895966150788) (lf 16912449576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338129) (lf 972862741730230294) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 8707601871202370748430) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 17249067261) (lf 8707908115977032499214) (lf 155659)) (node (lf 34636696838159) (lf 10939121708) (lf 34636696838159) (lf 34636696838159)) (node (lf 128106595147913) (lf 1144037459110920232) (lf 128106595147913) (lf 128106595147913)) (node (lf 827427) (lf 1130504672546062372) (lf 827427) (lf 827427))) (node (node (lf 9740061028098481635332) (lf 3408169) (lf 8781541981979301953572) (lf 9740061028098481635332)) (node (lf 10920940896786378440740) (lf 963886874261880867) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12322848423588385046542) (lf 14362935382) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1621353597059760168) (lf 1153059505665212472) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10134659219) (lf 3391829) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 31339772698647) (lf 1144024266716463128) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 891797947497889800) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986896947) (lf 1130533264412213352) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900690) (lf 3506557) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 1008893184392364062) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131)) (node (lf 17249001689) (lf 9445669789237164769288) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1089541) (lf 3350935) (lf 9445471637450629873684) (lf 1089541)) (node (lf 158336117096472) (lf 123156241842222) (lf 158336117096472) (lf 158336117096472)) (node (lf 8560262142083443753096) (lf 17046683692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990891) (lf 1062939679260966939) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3391797) (lf 8781695104366632828964) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 8264843990133075312664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5704933395) (lf 138553498501216) (lf 5704933395) (lf 5704933395)) (node (lf 16040943819) (lf 1107993270875504708) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 3359067) (lf 8781623070961850581072) (lf 86321931657363)) (node (lf 135801968418967) (lf 10469310492) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1130538755527983112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 1108015258960576620) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3825410069) (lf 10200834072) (lf 3825410069) (lf 3825410069)) (node (lf 139650796011678) (lf 8265105202209998159902) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101304989) (lf 1130512368053829652) (lf 15101304989) (lf 15101304989)) (node (lf 1153056760913526968) (lf 7674584201973245181964) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 7674584207470803320854) (lf 11074117765)) (node (lf 98967120789636) (lf 1638435) (lf 98967120789636) (lf 98967120789636)) (node (lf 59928551661581) (lf 1144031961552699438) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443580645) (lf 1130517866820010022) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246853) (lf 3506491) (lf 8707755006783841157158) (lf 10537246853)) (node (lf 1482805) (lf 918817891967893528) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 9371900864724097204300) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590605) (lf 1130537660177088582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3309923) (lf 9445804952201567518828) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 963856087935991836) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 1130522263121756172) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 5534689829625983565832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280490633) (lf 963856087935901724) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115943859833552900) (lf 12214255656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 1107970730417373204) (lf 1040479) (lf 1040479)) (node (lf 70926889492573) (lf 8781713105571002810380) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 9002758795676143108132) (lf 4765048839)) (node (lf 100066766635142) (lf 15033983072) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898132620) (lf 13423263798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171597) (lf 3391821) (lf 9445804913718660546598) (lf 1171597)) (node (lf 99517816152213) (lf 100065759117336) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 698136016694919176) (lf 134705007206549) (lf 134705007206549)) (node (lf 1958121) (lf 1153035862406725659) (lf 1958121) (lf 1958121))) (node (node (lf 87421443301523) (lf 3277173) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056381) (lf 139648446742556) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130493675953225742) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 9445471630853560107016) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 2953117731) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 117661166649384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510288977) (lf 1062934734277804054) (lf 6510288977) (lf 6510288977)) (node (lf 69826975227967) (lf 9445471634152094990350) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1204357) (lf 2105597) (lf 9445795893325266255886) (lf 1204357)) (node (lf 122608365592727) (lf 1597484) (lf 122608365592727) (lf 122608365592727)) (node (lf 128107668906181) (lf 112155286683692) (lf 128107668906181) (lf 128107668906181)) (node (lf 942187) (lf 891802896575283236) (lf 942187) (lf 942187))) (node (node (lf 13490004103) (lf 3391789) (lf 8560226089090658467876) (lf 13490004103)) (node (lf 128654337392778) (lf 1135023662652096579) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 116561923440716) (lf 6510223437) (lf 6510223437)) (node (lf 197919140249640) (lf 936856485035114564) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 14161207443) (lf 3539285) (lf 8707836088069808390212) (lf 14161207443)) (node (lf 65424633159703) (lf 9298077831044803428376) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 972852292208517128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 98966650126366) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 1130538755930636302) (lf 6510321741) (lf 6510321741)) (node (lf 16577667257) (lf 8707908112678497615880) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8560036929110215540756) (lf 4630585349)) (node (lf 352291) (lf 954862087988478004) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 1144031961552699436) (lf 15772262603) (lf 15772262603)) (node (lf 8929278100447367282850) (lf 1130534359360454692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3359031) (lf 9003074047650059616292) (lf 1155085)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 963882483865796684) (lf 14295916691) (lf 14295916691)) (node (lf 68726792478797) (lf 1153059506470518852) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670547) (lf 3490139) (lf 9076861048134287851600) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 963856087935942684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 1130538762373087342) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846101) (lf 109961363873816) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 13422133288) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 1130517865612050452) (lf 16980353229) (lf 16980353229)) (node (lf 1153055660596461752) (lf 8781388846397831544844) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 13221798021) (lf 3326229) (lf 8560117995003019984918) (lf 13221798021)) (node (lf 1026919682161262724) (lf 13691543628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 112162266251316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676933) (lf 1044926383417786406) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 3178821) (lf 8560226090190170095654) (lf 918820095354028164)) (node (lf 29140480991253) (lf 1134990677302902808) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 9372081008709192351820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324271) (lf 1153059506604736582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957885309060) (lf 3228009) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717040857240) (lf 7822230220953321111580) (lf 101717040857240) (lf 101717040857240)) (node (lf 14564384921) (lf 1130533258238197772) (lf 14564384921) (lf 14564384921)) (node (lf 69826975260759) (lf 7231790284410349322248) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 972861642219094152) (lf 86865915248670) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377215173) (lf 963870381587218472) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114603743) (lf 738675561106538518) (lf 17114603743) (lf 17114603743)) (node (lf 114852675792889672658288700) (lf 6051207674188580175886) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3211553) (lf 7969822192339821985828) (lf 13355786375)) (node (lf 1035927981061849222) (lf 17046986878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432399) (lf 123157516910646) (lf 5436432399) (lf 5436432399)) (node (lf 16040927463) (lf 1130517868027969592) (lf 16040927463) (lf 16040927463))) (node (node (lf 1712271) (lf 3539277) (lf 8560226100085774745656) (lf 1712271)) (node (lf 134702591025317) (lf 9297978751853001097240) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 698140414741495816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248919785) (lf 1130531064315183192) (lf 17248919785) (lf 17248919785))) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056383) (lf 1008916278163537948) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 13422100515) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035937878814244998) (lf 954875276826345512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025179345) (lf 1130537656955863062) (lf 123710025179345) (lf 123710025179345)) (node (lf 115457101795695841518534718) (lf 8781397854696597929998) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 6789140490831622602772) (lf 1204359)) (node (lf 999903581552459918) (lf 117653515894819) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013001) (lf 12214255660) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925349) (lf 936838892849070116) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3522861) (lf 9076734923155465437220) (lf 110511187370117)) (node (lf 11068316684945203691532) (lf 1135030262339436640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206733) (lf 139651667968076) (lf 15101206733) (lf 15101206733)) (node (lf 1908965) (lf 1130522266879852612) (lf 1908965) (lf 1908965))) (node (node (lf 29139004497941) (lf 3473751) (lf 7969930297422576746566) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 8265105198911463276568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1130531058946473992) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 1153059508886437992) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346069) (lf 3539327) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 112160789856286) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 738675560972320788) (lf 8389369941) (lf 8389369941)) (node (lf 16443580633) (lf 9445795890026731372552) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 8781532965983954173972) (lf 2483200005)) (node (lf 1400995) (lf 12215148598) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 1638446) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047258181) (lf 1153059504323035172) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3522871) (lf 9445804912619148918820) (lf 24740957888517)) (node (lf 3691405331) (lf 7895918115857467949080) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 963886881912307796) (lf 1744981) (lf 1744981)) (node (lf 68726792233005) (lf 1130522267014070342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525703317) (lf 3408225) (lf 8781713147352444665944) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 109961632120860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346977364) (lf 1130494775330652172) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664576181) (lf 1153055653616320539) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846089) (lf 1008913529116033048) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 376872) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1044916485665652756) (lf 1826911) (lf 1826911)) (node (lf 1007731) (lf 7969876222341210996748) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 9076861016248450646038) (lf 1543577607)) (node (lf 56628003282983) (lf 14227767363) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886871693) (lf 138550545711156) (lf 130305886871693) (lf 130305886871693)) (node (lf 15369543845) (lf 1071947981182058534) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 3293509) (lf 8560262118987189125158) (lf 25840603750407)) (node (lf 64324987297813) (lf 954846689523761176) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 138002668584987) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718443) (lf 1044949473161969744) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447000599) (lf 3506539) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 9297978754052024352796) (lf 417835) (lf 417835)) (node (lf 119311307448473) (lf 1107970729880502284) (lf 119311307448473) (lf 119311307448473)) (node (lf 69826975031351) (lf 7969669054559328321544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878684850651272) (lf 10603749406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172896167502018) (lf 13690830888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131228) (lf 7305649321597894688782) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 9445561718239270469668) (lf 11208417415)) (node (lf 31338833174537) (lf 117661167280214) (lf 31338833174537) (lf 31338833174537)) (node (lf 6376005647) (lf 1008916279908368438) (lf 6376005647) (lf 6376005647)) (node (lf 16577847527) (lf 1130531062167699512) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712265) (lf 3457359) (lf 8707908139066776682552) (lf 1712265)) (node (lf 6936804533563976614036) (lf 117657945423896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 1941713) (lf 1098997066737025112) (lf 1941713) (lf 1941713))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 8265060165114212745244) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 7969822176946659196936) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990878240020267148) (lf 112155286634531) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119310502125765) (lf 1144026463994478632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1013431976714764496) (lf 1153003976569872406) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9445881521099734106302) (lf 9445561706144642564110) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 8707800029585975410702) (lf 286725)) (node (lf 2080563215) (lf 123156241842216) (lf 2080563215) (lf 2080563215)) (node (lf 114912455614601) (lf 1008923970718318632) (lf 114912455614601) (lf 114912455614601)) (node (lf 843877) (lf 828752495148040219) (lf 843877) (lf 843877))) (node (node (lf 9740061028098481635332) (lf 3260711) (lf 7969885242734605287460) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 1008918473160097859) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375923727) (lf 9371954895824997842998) (lf 6375923727) (lf 6375923727)) (node (lf 15503777959) (lf 1130537659237564472) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3162451) (lf 9445804923614265196600) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 954873082366558232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 882790748243132424) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 1153040260453589080) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 10603528222) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1130531059349127182) (lf 2056403) (lf 2056403)) (node (lf 16577896665) (lf 7969885227341442498568) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1335443) (lf 3293443) (lf 8707601874500905631764) (lf 1335443)) (node (lf 6509797401) (lf 1335342) (lf 6509797401) (lf 6509797401)) (node (lf 8560226109437932765320) (lf 14362001452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990887) (lf 1130522264732368932) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3506479) (lf 9002983975657512042532) (lf 2885804043)) (node (lf 25841409253391) (lf 85772107743256) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843409) (lf 123159664394326) (lf 1843409) (lf 1843409)) (node (lf 16040960235) (lf 1130534361507938372) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 3227993) (lf 9445804931310846591046) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 900806797361922076) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1098963530357309448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 89620398538776) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 139648580960286) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 882790749048438804) (lf 15101305045) (lf 15101305045)) (node (lf 17248755897) (lf 8559955859918876213260) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 9076897043945958047764) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1008906383028650038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 16912449582) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564549) (lf 891803993939427366) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246859) (lf 3391803) (lf 8781478932684030279718) (lf 10537246859)) (node (lf 12282388627) (lf 819738698689347608) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 1144052857240010876) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980484325) (lf 1130533262130511942) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108525670533) (lf 3162467) (lf 9076861061328427384936) (lf 117108525670533)) (node (lf 31339638497305) (lf 10469359644) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384981) (lf 936833944040112140) (lf 14564384981) (lf 14564384981)) (node (lf 16443547829) (lf 6789041405042750504968) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507017) (lf 10469531676) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953868503918561476612) (lf 918833285130780712) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 778327) (lf 1130534358286712852) (lf 778327) (lf 778327)) (node (lf 2056427) (lf 8707836057283482812428) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 1008916279774150708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274567) (lf 1153012774474874918) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3293511) (lf 8781713119864653971494) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 1143997876691910680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 140754333728795) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958125) (lf 1130534362313244752) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 738668406630473742) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13798732086115580952630) (lf 8560027915313891016712) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1302683) (lf 963877533244899358) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 17046683688) (lf 1630279) (lf 1630279)) (node (lf 8657838175) (lf 1130522263792844822) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 8781388847497343172622) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105599) (lf 9445777878926756741134) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 98960543219756) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 119311039013061) (lf 1144052852273938472) (lf 119311039013061) (lf 119311039013061)) (node (lf 942183) (lf 882795697320525860) (lf 942183) (lf 942183))) (node (node (lf 1188972293469052934) (lf 3424553) (lf 9002902910864219226148) (lf 1188972293469052934)) (node (lf 10920940896786378424328) (lf 963886874261880899) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12322920488879407054862) (lf 15034024032) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1621353597059760168) (lf 891820483057057819) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 12013707411) (lf 3424597) (lf 9076689904751377694788) (lf 12013707411)) (node (lf 65424767508519) (lf 7822338305145354944536) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1071984265065775208) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 10603560990) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1130534357884059662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001657) (lf 8560262102494514708488) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6789149498030877360148) (lf 872488965)) (node (lf 158336117080088) (lf 12080930868) (lf 158336117080088) (lf 158336117080088)) (node (lf 1663051) (lf 112163608428588) (lf 1663051) (lf 1663051)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3424565) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 9297861658262689251352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 139653010145376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 3391835) (lf 8707908152260916215888) (lf 99516071190675)) (node (lf 105015642742935) (lf 109961632088092) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1153006725885853704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781667380) (lf 1130538762238869612) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5972893717) (lf 10939990040) (lf 5972893717) (lf 5972893717)) (node (lf 565315) (lf 9371909846634584522782) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 936830091722448916) (lf 14832804045) (lf 14832804045)) (node (lf 1153056760913395896) (lf 7969732107153134878732) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 125356406513826) (lf 1638563) (lf 125356406513826) (lf 125356406513826)) (node (lf 100344827939109294114947140) (lf 1135030259721961518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241477) (lf 972868784883023899) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758472325) (lf 3522875) (lf 8781541983078813581350) (lf 13758472325)) (node (lf 31339638579237) (lf 954846689523728408) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135037413930598604) (lf 1130538759688732742) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957885309074) (lf 3342691) (lf 9076897092324469669996) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 1134992876326207516) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 1044920335097200652) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664330421) (lf 6051198663690790535176) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007061) (lf 963859940924637212) (lf 119309428007061) (lf 119309428007061)) (node (lf 117111747322053) (lf 109963377033256) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 1130538756333289492) (lf 778271) (lf 778271)) (node (lf 68727329366109) (lf 9076861010750892507148) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9445480653445977653284) (lf 9597689991)) (node (lf 126456052375714) (lf 16912769148) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798663) (lf 891813891691561016) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026924173) (lf 3440973) (lf 7305793459875714990136) (lf 14026924173)) (node (lf 134702322573461) (lf 900819991233216536) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1130481580922486792) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248936145) (lf 1153035864219058256) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615582834835) (lf 3309941) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 918844285615964188) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 1130494775464869902) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 6789149491433807593480) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329101) (lf 100066497314856) (lf 1946329101) (lf 1946329101)) (node (lf 118210990497927) (lf 123158724870184) (lf 118210990497927) (lf 118210990497927)) (node (lf 8657838169) (lf 1130533258909286422) (lf 8657838169) (lf 8657838169)) (node (lf 115457138711704186634747998) (lf 6789149494732342476814) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 9445804900524521013262) (lf 1335429)) (node (lf 855771350710796430) (lf 13423108140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502109321) (lf 123151745138732) (lf 119310502109321) (lf 119310502109321)) (node (lf 942147) (lf 891802894427799588) (lf 942147) (lf 942147))) (node (node (lf 110511187370119) (lf 3440941) (lf 8707800041680603316260) (lf 110511187370119)) (node (lf 24741897609229) (lf 1144030862041055299) (lf 24741897609229) (lf 24741897609229)) (node (lf 184724396580940) (lf 117661435084876) (lf 184724396580940) (lf 184724396580940)) (node (lf 1908967) (lf 1130517868833275972) (lf 1908967) (lf 1908967))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 8781623064364780814404) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 972862740790706184) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 1108013062084804712) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910037) (lf 3441023) (lf 1677910037) (lf 1677910037)) (node (lf 138551150149788) (lf 100066161770526) (lf 138551150149788) (lf 138551150149788)) (node (lf 8389402717) (lf 1153059502846640142) (lf 8389402717) (lf 8389402717)) (node (lf 17248985321) (lf 9445777875628221857800) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 7969822183543728963604) (lf 1409392645)) (node (lf 417827) (lf 963869282075697204) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 12080021550) (lf 13758980235) (lf 13758980235)) (node (lf 1876069) (lf 1130537657895387172) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 3408183) (lf 9076861023945032040484) (lf 24740957888523)) (node (lf 3691421747) (lf 900806797093486616) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1008918480139583564) (lf 16309215443) (lf 16309215443)) (node (lf 68726792478765) (lf 936857584546742342) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283283) (lf 3539291) (lf 9445795929609149972560) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 85764994334748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 1130484879725854732) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662549) (lf 1153052356893474926) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410057) (lf 918817891968114712) (lf 3825410057) (lf 3825410057)) (node (lf 1614019) (lf 112155286667304) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 972862741596012564) (lf 14832738461) (lf 14832738461)) (node (lf 2056315) (lf 9445471633052583362572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 9445561710542689075222) (lf 7231862348606289805445)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 116560312827956) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 1130531060959739942) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3195205) (lf 8707800042780114944038) (lf 1171471)) (node (lf 31339638464533) (lf 1143997876691861528) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9298122900026426048596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438291503) (lf 972891879123910736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3260777) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 100066027552796) (lf 499763) (lf 499763)) (node (lf 15101272277) (lf 1130534357749841932) (lf 15101272277) (lf 15101272277)) (node (lf 69826975260727) (lf 7969660047360073564168) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 972878684850667668) (lf 810734798842003486) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111478853765) (lf 1008906378532012072) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321375) (lf 1130493676490096662) (lf 15101321375) (lf 15101321375)) (node (lf 114852675792889672121417788) (lf 6125057700878335901710) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134610055) (lf 3244321) (lf 8560118002699601379364) (lf 10134610055)) (node (lf 31338833174565) (lf 17046683715) (lf 31338833174565) (lf 31338833174565)) (node (lf 6376005703) (lf 138550679928886) (lf 6376005703) (lf 6376005703)) (node (lf 16577798375) (lf 972878680487821339) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155209) (lf 3359055) (lf 9445669815625443835960) (lf 1155209)) (node (lf 134702591025301) (lf 13423018008) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1130485978969063432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941737) (lf 1062968269717995608) (lf 1941737) (lf 1941737))) (node (node (lf 118208171548823) (lf 3277175) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 1144024266984898588) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 882783600545136654) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 8707610875103090622472) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 13423108136) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 963882476215304232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 1107970730551590934) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204310388959) (lf 9445480641351349747726) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 7305649324896429572116) (lf 1335431)) (node (lf 8191210140077751713934) (lf 117653516083244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035209) (lf 963870381587218476) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990885) (lf 936838890701586468) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 3359023) (lf 9445669804630327558180) (lf 13490135177)) (node (lf 11068532865973856059428) (lf 1135030259721961539) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206733) (lf 117661971955796) (lf 15101206733) (lf 15101206733)) (node (lf 1908937) (lf 1044942876092203076) (lf 1908937) (lf 1908937))) (node (node (lf 46731190542357) (lf 3490135) (lf 8707800060372300988486) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9298122867041077215256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1062934733338279944) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 1071986464089030764) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677910025) (lf 3211649) (lf 1677910025) (lf 1677910025)) (node (lf 8523341879) (lf 116558836432926) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1130493676355878932) (lf 6241820701) (lf 6241820701)) (node (lf 16443580601) (lf 9445804897225986129928) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 7969930269934786052116) (lf 4630683653)) (node (lf 1466531) (lf 12214362166) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 13690830894) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047258149) (lf 828753601303609382) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674757) (lf 3178809) (lf 9445831934216913190948) (lf 42334217674757)) (node (lf 7717969971) (lf 8264852997332330070040) (lf 7717969971) (lf 7717969971)) (node (lf 48933972369477) (lf 1008922878186094676) (lf 48933972369477) (lf 48933972369477)) (node (lf 13429788191944845590604) (lf 1044943975603830854) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516071190661) (lf 3440993) (lf 9076861052532334362712) (lf 99516071190661)) (node (lf 1515577) (lf 918820090991181852) (lf 1515577) (lf 1515577)) (node (lf 1549287205854937112) (lf 1130504670935449612) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16980549861) (lf 1153055653616377972) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 89620666974236) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 13422149672) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 9445624755439914237964) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 30239321546759) (lf 14228676692) (lf 30239321546759) (lf 30239321546759)) (node (lf 130306155323589) (lf 139650057355316) (lf 130306155323589) (lf 130306155323589)) (node (lf 9003074085041038983332) (lf 1130534359494672422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154239495) (lf 3342661) (lf 8781623047872106397734) (lf 3154239495)) (node (lf 93089501971846011145191444) (lf 1143997876691894296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 129752774959212) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718439) (lf 1130531063778312272) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650327059) (lf 3539307) (lf 30238650327059) (lf 30238650327059)) (node (lf 417819) (lf 9371765730346996776988) (lf 417819) (lf 417819)) (node (lf 14564368537) (lf 1130538755796418572) (lf 14564368537) (lf 14564368537)) (node (lf 13798732086116386390102) (lf 6125057697579801018376) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 14227767336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144037465621446814) (lf 936831191234076694) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131196) (lf 7674584203072756809742) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 7305793448880598712356) (lf 13355901063)) (node (lf 57728185999399) (lf 123158725419104) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449747471) (lf 7896125297933001785398) (lf 7449747471) (lf 7449747471)) (node (lf 16040911047) (lf 1062950677531951160) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358739894408) (lf 3490127) (lf 9445777902016500924472) (lf 114358739894408)) (node (lf 9002857885867424759972) (lf 123155503644696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1130494775062216712) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105577) (lf 1130537661385048152) (lf 2105577) (lf 2105577))) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 9298077833243826683932) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 936833944174329870) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 8560117987306438590472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282651873428) (lf 112163272884264) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128106595147973) (lf 963886874261880872) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153045214564942040) (lf 1153059503383511062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099733975230) (lf 7969885230639977381902) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 155655) (lf 211114890608764) (lf 9445669792535699652622) (lf 155655)) (node (lf 4228112407) (lf 138546786926627) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906183) (lf 1135024762163740712) (lf 128107668906183) (lf 128107668906183)) (node (lf 942181) (lf 828752501791981604) (lf 942181) (lf 942181))) (node (node (lf 1188963496369373188) (lf 3309863) (lf 8560181053094384680996) (lf 1188963496369373188)) (node (lf 57728185999369) (lf 1135019264605519939) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449665551) (lf 13691846732) (lf 7449665551) (lf 7449665551)) (node (lf 1908841) (lf 1130538758749208632) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 3293523) (lf 9445831945212029468728) (lf 5570224147)) (node (lf 1499191) (lf 963880281621315608) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1130511267736879112) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 1153059507812696152) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 109961766305822) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1062934733740933134) (lf 1728667) (lf 1728667)) (node (lf 16577896633) (lf 7969930263337716285448) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8781388850795878055956) (lf 1597587)) (node (lf 158331687895064) (lf 548910) (lf 158331687895064) (lf 158331687895064)) (node (lf 8560262138234951729288) (lf 15033172012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3522863) (lf 9445705833427346587684) (lf 9597722763)) (node (lf 34637770711055) (lf 900805697581842456) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 15906726091) (lf 1098986071620747332) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 3277145) (lf 8560262142076933308496) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 8264852999531353325596) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130537656016338952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 64328208916533) (lf 1108015258624950299) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 48932092846103) (lf 83567380365336) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1130511268542185492) (lf 15101305037) (lf 15101305037)) (node (lf 15638143161) (lf 6125057699778824273932) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 6789140491931134230550) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 1008906378532118582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162573) (lf 17046683694) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472331) (lf 3440955) (lf 9445561719338782097446) (lf 13758472331)) (node (lf 16308953267) (lf 10200875032) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676941) (lf 1071965573368102982) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136348821) (lf 3195235) (lf 9445795942803289505896) (lf 117110136348821)) (node (lf 11511025036863824265240) (lf 109961632137244) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764505) (lf 1130517865075179532) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 8559928836122088685576) (lf 16443416757) (lf 16443416757))) (node (node (lf 119309428007063) (lf 13087506460) (lf 119309428007063) (lf 119309428007063)) (node (lf 11953940561512599404548) (lf 954862082686615592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523604055) (lf 1098963531162615828) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 8781623033578455236620) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 8707610890496253411364) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 1144024268595511348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274535) (lf 1153012772662894630) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 3342663) (lf 9076861025044543668262) (lf 86871016292486)) (node (lf 101716973740197) (lf 98966247473176) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 698134917183275016) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248936169) (lf 1130537660848177232) (lf 17248936169) (lf 17248936169))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 123155772080156) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 738675560569667598) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 1269907) (lf 1269907)) (node (lf 6912925767) (lf 112163608428584) (lf 6912925767) (lf 6912925767)) (node (lf 8657838173) (lf 1044920335768289302) (lf 8657838173) (lf 8657838173)) (node (lf 70927023792239) (lf 9002749776382260445198) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1106053) (lf 17249067233) (lf 8781713106670514438158) (lf 1106053)) (node (lf 105014031999119) (lf 1335340) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107132035269) (lf 100059182383148) (lf 128107132035269) (lf 128107132035269)) (node (lf 843843) (lf 1130511269615927332) (lf 843843) (lf 843843))) (node (node (lf 1188972293469052932) (lf 3457321) (lf 9445624768634053771300) (lf 1188972293469052932)) (node (lf 3154485291) (lf 963886881576763476) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879004368910) (lf 16913072252) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1621353597059760168) (lf 891820486613844036) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14161191059) (lf 3473749) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 65424767508503) (lf 7896125281440327368728) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 936833943771676680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1130534363923857512) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 1008893184392396830) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1098963530759962638) (lf 1810525) (lf 1810525)) (node (lf 16577798361) (lf 8781623031379431981064) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7674593213570546450452) (lf 1409359877)) (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (node (lf 630859) (lf 123158724870188) (lf 630859) (lf 630859)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3473717) (lf 9445777891021384646692) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 711652307095502872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 139654889193596) (lf 14430150867) (lf 14430150867)) (node (lf 9224444023324234301610) (lf 1153029265336860699) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 3440987) (lf 9445777915210640457808) (lf 117108257235091)) (node (lf 135801968320663) (lf 918820090991149084) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1153059502443986952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 1153059509154873452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 10201096216) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 9371954882630858309662) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 936833944576983060) (lf 16980353237) (lf 16980353237)) (node (lf 1108019664322756792) (lf 8560027917512914272268) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 6789149499130388987926) (lf 11074183301)) (node (lf 125355399856260) (lf 1638467) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344237589254090412032012) (lf 100067638165556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758603405) (lf 3350935) (lf 9445624769733565399078) (lf 13758603405)) (node (lf 31339638579221) (lf 963853888912687128) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 9298122895628379537484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 1153030366660919366) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 3178857) (lf 9445840980998586548332) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 98966515908636) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1130531059214909452) (lf 14564384969) (lf 14564384969)) (node (lf 9298262528114529304756) (lf 6124985639985762959368) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119309428007049) (lf 1008895937198424092) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840344261) (lf 918834384642424872) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 1153002877058244628) (lf 8523603999) (lf 8523603999)) (node (lf 68727329366077) (lf 9445804899425009385484) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 7305739405685070168100) (lf 10134560903)) (node (lf 126455045701766) (lf 16912449603) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898083468) (lf 116560447045686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798631) (lf 1130512370469748792) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171593) (lf 3457357) (lf 9445615772429915291704) (lf 1171593)) (node (lf 103916265447589) (lf 7527091320773662916632) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 698139315229851656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105583) (lf 1153059507275825232) (lf 2105583) (lf 2105583))) (node (node (lf 118207768879251) (lf 3162487) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 954873082634993692) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783959) (lf 7674593206973476683784) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537050976269) (lf 1335336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575462789314) (lf 138551887888424) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8657838161) (lf 1130534358420930582) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 7674593210272011567118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 2105569) (lf 7969669061156398088212) (lf 1597573)) (node (lf 999886538786652302) (lf 112161125400620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595131529) (lf 139646432821292) (lf 128106595131529) (lf 128106595131529)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778629) (lf 3457325) (lf 8781587017975575740452) (lf 10268778629)) (node (lf 33538124849165) (lf 1008923970718318659) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432137) (lf 123158993305676) (lf 14027432137) (lf 14027432137)) (node (lf 15638257865) (lf 972885277557686299) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 3408215) (lf 9003074065242245660740) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9298113859841822457880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1130522262853320712) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 698140415546802196) (lf 6510321693) (lf 6510321693)) (node (lf 17248985305) (lf 8781713103371979554824) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 9076626827968315326484) (lf 2483134469)) (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 1053954476615417994) (lf 109963242799150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315726437) (lf 1130538757407031332) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 3424567) (lf 9445795905419894161444) (lf 42333143932939)) (node (lf 3557187603) (lf 7526983234382605828120) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1135019269706186828) (lf 14430134419) (lf 14430134419)) (node (lf 68726792429645) (lf 1130517868967493702) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86321931657349) (lf 3318163) (lf 9445804936808404729936) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 819740897712635932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1130485979237498892) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662517) (lf 1153059509289091182) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972893705) (lf 963877532842246168) (lf 5972893705) (lf 5972893705)) (node (lf 1630403) (lf 116553870049320) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1130522263658627092) (lf 16980353181) (lf 16980353181)) (node (lf 1024123) (lf 9445480640251838119948) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3211543) (lf 9445669796933746163734) (lf 1105927)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 117659824472116) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497675) (lf 3227973) (lf 8781587019075087368230) (lf 2080497675)) (node (lf 64325255864357) (lf 819738698689380376) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9372081019704308629600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449927727) (lf 972891876976427088) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650343447) (lf 3309929) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 7527091322972686172188) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 1098963530625744908) (lf 123709622493337) (lf 123709622493337)) (node (lf 65428660084791) (lf 8559955857719852957704) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7969822186296669536392) (lf 10603487262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 1135007169977434152) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 1130504671606538262) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 6789140487533087719438) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 8707691955289546227748) (lf 11208351879)) (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747527) (lf 139650191573046) (lf 7449747527) (lf 7449747527)) (node (lf 15638257863) (lf 1130522266074546232) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026907785) (lf 3408207) (lf 8781623057767711047736) (lf 14026907785)) (node (lf 103915996881045) (lf 112160387203096) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 738675560167014408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248919761) (lf 1130533263338471512) (lf 17248919761) (lf 17248919761))) (node (node (lf 100615582834823) (lf 3309943) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 7822338307344378200092) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 16577650871) (lf 9445480638052814864392) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 13422321704) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 1008918473160097832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345441489) (lf 1130538756467507222) (lf 141302345441489) (lf 141302345441489)) (node (lf 140204310257855) (lf 8560117990604973473806) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 7674584206371291693076) (lf 1597575)) (node (lf 2080612377) (lf 123156241842220) (lf 2080612377) (lf 2080612377)) (node (lf 128107668906121) (lf 1638444) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876163) (lf 1130517866685792292) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3408175) (lf 8560262117887677497380) (lf 900803497552822404)) (node (lf 11068532865973856059404) (lf 1144037459110920259) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712333) (lf 123159530176596) (lf 1712333) (lf 1712333)) (node (lf 1925227) (lf 1130531062973005892) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3539287) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 105015777091751) (lf 9372080980121890029592) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1130533257969762312) (lf 135804653068487) (lf 135804653068487)) (node (lf 64329148440629) (lf 1130534364192292972) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3825410071) (lf 3244417) (lf 3825410071) (lf 3825410071)) (node (lf 4228243487) (lf 117658348077086) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 747682760227078164) (lf 8389369933) (lf 8389369933)) (node (lf 16443449529) (lf 6051171644292049518604) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 8781587009179482718228) (lf 4630814725)) (node (lf 1351717) (lf 109963377926198) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 14227767342) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852630117) (lf 1130504672680280102) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3277113) (lf 7674674288259443916838) (lf 42334217805837)) (node (lf 12282405043) (lf 9371657641756916432920) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610195) (lf 1135023667752697940) (lf 64327403610195) (lf 64327403610195)) (node (lf 13429720636300764741676) (lf 1044943973456347206) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 3473761) (lf 9003083083436616695896) (lf 117108257235077)) (node (lf 31339772813353) (lf 954848888547016732) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346977304) (lf 882790748511567884) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980549845) (lf 1153059509691744372) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094462613) (lf 810737553593761820) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 123151745138728) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 1062934734143586324) (lf 794719) (lf 794719)) (node (lf 2072827) (lf 7969930265536739541004) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 7305658340891777351716) (lf 4764803079)) (node (lf 30239724199943) (lf 14362632278) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912724033677) (lf 918844287226576948) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892455) (lf 1098969578946330662) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3162439) (lf 9445705834526858215462) (lf 3154370575)) (node (lf 93091568025198314593337380) (lf 10200924184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 138004682096667) (lf 134704470319253) (lf 134704470319253)) (node (lf 139654017663206) (lf 1062963871671484496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832446984211) (lf 3178861) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007659) (lf 13423050780) (lf 1007659) (lf 1007659)) (node (lf 15101272265) (lf 1153006726154289164) (lf 15101272265) (lf 15101272265)) (node (lf 13798732086116386390070) (lf 6789140484234552836104) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 237595) (lf 918821190502998046) (lf 237595) (lf 237595)) (node (lf 8412634141899923931268) (lf 14362001448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 936831194120192022) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 7969732108252646506510) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 7674728330355460833316) (lf 13356032135)) (node (lf 57727112241161) (lf 954875276826345539) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449698375) (lf 9298077847537477845046) (lf 7449698375) (lf 7449698375)) (node (lf 16040911015) (lf 1130533261190987832) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3539279) (lf 8781713129760258621496) (lf 1204243)) (node (lf 9002857885867424759956) (lf 138548666662936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 1908945) (lf 1130538760896692312) (lf 1908945) (lf 1908945))) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 9371864809538799108124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130517865209397262) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 8707691939896383438856) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282651873420) (lf 116561319460904) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 110514274869385) (lf 1008922871206674472) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153045214564942032) (lf 747687700647411739) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099197104318) (lf 8707754993589701623822) (lf 9445881521099197104318) (lf 9445881521099197104318)))))))
set_option maxRecDepth 524288 in
private def p37994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec3bf82e98c561b7a109c10b09c6053c174920103ea07dc00e8019076a387c70d80cf07c6187430d851504260a4c1bf42138032387c70d821324754ae649b8956a56f483c4a752b5864e426a959c1b7011948661d68645098a0f22296c3b707fe4862295c52b0af614b2958c07f23494abe2578528a55b1c3432b8632a557131c1e452a9875a01a42869299a5264a640b352a78cae138490d5161876a4582952c05b02ce000c04552a386264a0a950c8cf12b21a2a94fc3fb0d1e18ec83f529d806200b47d5529b875e0fac0b29299a4e2238a94bc1a5252b140458352938cda14341f55291a4be017c947c957251b022c945c93710794a260e2806f013d0ce6340807307e90cde19b836d06714a1e030820502c94a1603080a1001948161179204a50708c493b528184620c3413e8265244a1a4293fc6df101a1ff293ec51907e949ee009800f030d49e60078188a4ef199c033826487df0edc1f75275846204040cc830b04ca059c939c88524e3259442c430580f20fca180c30506ca0c028c7c07f231d49be0ba85d90a5149b609d85b109e525c630b875d128e25fc4b8526b98b60e2c60c418f8aee15c41d387fc8317063c00d818aa4d31dc48f0475f8cc618e43828689129e25f44b7875ea4cf08dc025824aa4cb042c0a452518942157c92840c9804203248b45263902a17fa930c989112f259c44b489b91a2226a92fc6650d1d49763c0909ca4b71e042795259851e0aba129c65b04a5495e26e858ca4ab0e94139525382160622928c8170c01493e36c848d11d6261447b515f855e1ee48af524d919e2562925c6ef0f650916117803705320912924c10b029d491e65686d91885484e1b09213130145ce0f291730b1948f6099923c8c0708e48d146018c0615c43005245933623361b088d11199490e18c9241932a22de4bd88b6a47f0ed432b83e30b6213b48a8523d8b62454291dc4370b1907fe0f181fea47312c438b523792fe25a291ac30d04c948ce00e8632a4630ebc03583ea92d725944b5522f847219fc319522d84ca48ae45388348a2b044c28a84b8a45319fc038826e90f7022443d922792fe20da912c8a7129d488e46f897d1069488674282d51b91487e267921d930e24364bd890ca4370ed420a9219808e0f8290bc6330f861c4c2c6521580a20f82909c991118548461d683c6a41f25f446f520d861a2f32905c22f04891f463db87d0a4131edc1c387d08e1f1f0c3875207875a18ec1e3470f8e1e1632902c2d50c7a00ec12352038c761a3a45ec347110225f445e474d8e9a1f7a900c10b029547fe2178593089d47f62ed83a90ffd458e1d291628efb16b41e684668e931f042eb877d0ff91ce63a487390c6547ee1c586bb0fa908660f28218a3f31efc2d7873f0fc51f862d987e082a71efc3ef87e10e1a1944319414d829a004c0a9400b8016000c22280c0a3ef08dc022865905e609428fac05107b947ce006881f903e20728f8c6ab086d47ae03e91eaa3df1f043b387fd0af61c5a8f6c98f127146c60048001236147ae1db85230d020fda8f4c53d23cf46b441d51e58c7a09128f1c23923c546e61db91b8a3c70c8c13851e1874e1fea8efc51707e9136e26d84e70b1922fe11c867904dd208e3308690903722f445f881b104625bc4aa91dd8ec6181c34751b3801200048d951db858e0dfa8ecc5ad08d5475e028814ea3ab0144276814ea3a725f44a751d19046249c29e51cf82160632400c7c1100147364b288bea37f0edc8df51cb876a08dc029802892db12ec29e484f8ca611841f14007800e00044274827904e25b26c5cd8d1b1616328e4d1c312a1471e32d805307bd471649b88da909f049c427853ca38725fc43d51c189f614f28dfc51908020fc28dec403237719dc8d451b98a3210041fa51b7898e2c1243fc10d06fd20ae415887e90a724a4092882b10a546d601480b183d202c28d9c63b0d1e45fc1e451b18a7a46141e451af88962f9a8d6c965124d46ae1db83f0a3530edc1f9515d847245728d2c3b72349457613886790d0a109a47dd15d11f5469e3e082730cfe1a0c40051a58d0a0fca8d1c68304e1468611c8272a33f042c0c3519d828a04cc014413f825e04fc01441fd8b6207f28cdc5ad09e146661db83f6a32f0edc34283f6a32b1ac414e484592e6211247ac99111e9460e46c885192ca21424b1c97312c5213e8c1884e933f25cc4cf51938f7e1f828c8c97f11a9463e3428270922b264448a482f905e23ea449c9851125463648a8991130124764a1891c905b20b448c518b923a250c45c517d83c645f28c4c8db126e21f28c3c53d230b23548c1c97f124545f62db917c8ff71f043fd51818d1e45fe46a897f12a145f61c981fea2f722b44bd8986a2f320c44c55177931e26028bac23b047a0dfa8b3c7b722cd217e4c2885ea2e7044c10c48ab930a22aa8b8c3b9077616328b7c4a90a2545b61db867d00fa0fca8b5c38f027245428b4c1ff03f60e3c0a751678b461f4a8b2c14103b5458e0f281730431458632b83e0914f25f444048339066229a4a2c81b128a185a8afd1590fe145764b38996a2b70abc8acc9971147259c451489d932222728abc10b005145560f2821aa2a712bc2794983930a260a434c99110d121be4a1886e931f26444c74831906221920fec1e3027607f28a8c1e303f9) (ReplayFast.packedGroup 6 0x426c83f901f09fe131c0d98b05160e12bc27885710a494cce1d7878f0f36426c84c8705013e00ac023804320fe407c32282d9099a0f24998c8270e5d4cbe8388193038a06f484888bf20c24cb484d809d265d4cb6338806b09fe0c3499692d6a65f407c84890710f121e0c84e860121320c042f682d918c94cb647288df126e25f44bb89210ec64c0438290990f2a427294ac69d25294cae08084c702ce14f442d9329919e24a294ad04b20e24a540c98199203e4ace021809ea52b412c8389083117e418418592b315da0cdc3c78777252a4242959d071061619c403483af18c6424428083eb11c6259442c816901de4aca993d01f20e2426418082d915d1318e838878f0f36154c0e5909b21320c0480f850d05b2318a992c1ad203d4c8e0ca901ea56b13ec27f92b503194c8601c8101098e07b4092531f876a0f8298ec1ab203d4c6e0dc9090a5874b0c1f55235a5c6023c183923521354c662d881faa62f08145c35315807a131c08083c902ce4c4e469931192fa2152987c30b04c94c3623183e2a5ef0ed402692f6a617182430386050a1a4a4c18792eb91ca4bac3b152ff89c6139497f907ea6134b5c961808ea60f1bac84b408f8462023a1a4c30d06160d2484d530591aa131c4bf89230a8149f633b83b7080e49f2313c6270c5200a297dc3af06264a4c97192c3a586239297bc46307bd48d628d818ca3bf0edc33a840723bd0ca6849832925f648d431f90990f3a41c413d90610cf24bda981c1b7260317b429f52ff8c8a426297ec4570b1948d691a92fb8dea425297cc7670c6548d630586070c0a18fc320909920fe1e6c3c1879d076a424484d90710376023441f883d119e24dc4738979110e25c484183fd25f2418402e9234a5f308e433c83f509f61d943b1497180be4b5a194d09306521bd44b852ed834a016c97652f3834a19b4979494792fe251c30b52eb926e25da4b8d09512e20edc33b92f921364bec830827b20e21e9c3d1879d2122427484c87050f924bac01984c524321ca4413c82711b525be4be896ea5f725c433b92f4a5f319dc1db879120e209ec830823904e21ddc1fb52ed80664864974d227010d25c684a9083075e4ba432f86790ce619d48309097213608c413d86a120e21e9c3d1879d2122427484c84ff0fce1c144b852e980be4be484892f720e21e8c3c8879d25da427484d909920c219b496b84ff0e0a1f2447088e512fe24dc4b489770e521cac3b184bb098a1324165831320fe407c825805125d14be63d3907125ef09ec83092f5847209ba979c05f075e14041f588df11c625f44b2883510b24bba978c1a9203d4bb602f83af047219e48f1827120960c1c192909b2526143446f88e312fa259441a885925da42440d292ef810e000c0b352ed80be1b9c0ce8086865b12ec19652e584620174047c66f246902360468001011d4b6e1928270a42b0eb401983c886530ca437a9092a39f017c373878f0f4e022484d9071107a0c3449b888725c523060df91ce8ecb0c1c138469f876a4b6a194d093212a1a7c1db92e521220ca4830805d118241c490a883712fe25a43d187910f3a427484d90990e0a1f2439484bb098a132483f8765203d4ba60df9248a42b19dc1db8e1f1c36023404481a5036200ac019929d2096407c83f83fd0c9a0f841ef83f5095e13a422c85210b19230602e92e5212219dc1db81bb011a20dc41e897f126e23544b4888711824854185830d2096426c29192e8a42b08c41db8265068e1834337909b0f121e0c84e90990f920b64394901f0976131483f876587fa193490a43498a46412a194d2e5212219dc11c832920e2478c8258271034a0d3c563432984724254194918e865b1314264907f242a407a194d2e5212208e433b83b7060e0d248258329065a1d94975d07f07fa0fca3b2c1bb00661d940479227a44e23523b2c1bb1c3e386c1d6803307920f1c263808f0976112c80f883d1f56042c49b8049118200a41a380a905960dfc0fa815086930c1c97290910376016c046883d126e23041a447618eca18343b052e98f060fd484c83fd20fe4b9e0199218a5cb19dc1db840707e54ace1028fdc8d3f425484990830d3e4aca96dc05125b54b8e118867104c94b8633c91e28d3f1a7c45f9060a5bf418496ec67923411a7e02f86e7011220f449b8887107e233c47383af046219c43c7909b252609948258307061a1a7c0e390708dcf00ac019802f25b91a7e84d867104620ebc70f8837107e20f44bf88cf126e251c473888707d6099427d87570316185c34f86a1212e19cc36f86e70752176c3fe52dda03e41fc27183b50c9a4b6e20983e0a45b08c40d1830b245a0232959d2db0f22420c848805f21364b5c46f897d106a4aca96dd0832122017c83881bb011a20fc46788e725ae426c848869d0f12427430085ed17d94b661a78acea5af0ebc33684ff07d54b5695f83eaa5a70ea4968c5db04314b3e189878d21354b369508888a5070c2c16c88bd25054b2e27083e0a44b199c1859283244a4af2964d19111c14b1e007801b09ca4b1617a814ea58724dc44352c1a1364a4c95fc8e525734ae434452bd8c6e1a3a91dc671075e3f7470d821b036e176c91d52bb80f6418403e90830ce201bc7b083af00ea3f740c18057075206dc91dc08d107e233c47383eb090e13fc84b909b0a2b)) (q (ReplayFast.packedGroup 6 0x412c03e930d038e0edc0b2883f107a463c467893720c2256444382310cce0994183818d00261a3c94f86350c7218ec84c92cb20fd4d9e2669361875a0f229aec889119e2564347863926dd4c0e7b09303033a4d92981d30d02ca20f449b8887231e418495187932135463e41f88cf12b24c3410983b702ca08e403f868507ea463c1929302a61b41c49b38213076e3d840b2883f261a233c02b805d00b62564830904b0d0a0fd49ad9302a61b084c1db8165107e20f4467893712b2221c986807d26ba426c331808f253e418434283f4a6bb059434092ef253e199c9ad9060a68b08c4132530d907a24dc443883f119e256410983b702ca412c987906100fe1a1498683f526074c0c84d530f8462199c987530da68a084e7b0816521060ebc332805f042613ec1f588e511be24dc4be8957106a497c31c863b213241fc270930d26b9084e84193611ec2017c0b2936920964db4830937104260c1c971879f1112426446789592651084e9b081c703163d8402f935d011200ac019802f20fe407c10988c0a61b01349865371a1064d840b2883f119e2564994936f8f3e42629b6d08326c24da4825823926d70c8c03d826aa6d34da484d908326c23d8402f83af2526143446f897d106a06740458acf005e073480f5369a1061e4c9b052f191824bc29b3cf61036a4d960468f60a6c341c49b08f60a66f4cdc9b1c8cf107e02329b0d337119e20fc9afc1b501194d7694e8088a66f05943329336a6b701ec9acc239065e468a986c3b502ca199492f92bd0c6a4c3484a53578f0a42628eec95912f247729a7c239231e4cfc183934f2096233c0d29355907e216c9525353a136198c34853518c0a1a4a9a7c97912b2059418383252136198c8ee432980b64d3419492f2a3ab480c347907f0c72426417a91d4a67f08e499f52d98472463c192909b0a064b629a6c02f0362022a9a5c79921394d1634083b726894d2641f88cf12b2208c84b867d07ed4d1e28083eaa68301749a0823920c14d1603f83f6a68715bc48cc91912f624ba9a0c05d00b64184825933f8646463a99ec0ab0b194cee03c9198a67320fc467933792b21a42994c63924bd4b6e34192daa60f407c01781a901154c0e331929ea5434a8441f524da49a20fa97fd22701154bce080819b02cd4ace0e492b2a4fb01f493e52ef876e01f429183f4a4eb019c93a52ed8cee0fce1db807307e54a5627683e092c325fc4b052358c8a1334397522d84f60c3445e808e909325f442451cf8042039a849c1cb25651a7e326869e98c701ac91a48c39022174c2ff469f89c61a7a40ec99111860d82194c85912ca20ea0b2d0930652015c0b2807f00fa01cc830904b1ec220743d387910f3a424484d9099034a0c4c33785030e0a1d8c4ba897912ca233c41d885b25dd21560018086903b01f4039807f20c23d84838805720960cb43359306865b09ec91641658652015c849908302ca0cb403780712096418433887a70f221e74848909b2132140496b87050dcf0c4c97541278202066c263803d024d184697f921b20fd0cb6849832902ca420c7b087a70f461e44848909d213625c427f88df12fa2484981422b8362132429e40d7805e040406b808682cb420c1d7805720e20594037807100da412c8308fdd061619c419686112122069c1154611a0c241c4825830b083e1e3c94a432d80e24184338907100de412c185806d1fba0ebc02b8193012a318c848822b8a020fac471896510b208140b44165a0e2420c02b8f610456059484881bb065a418413d8611209601d4841867121223d841d78057011a20fc41e88cf126e239c44383eb25c613ec183818b257648ea308c5010dcd0cb68388f612106059402b807b00ee412c7ee9083212214047b081bb25e6426c3c4909d065a000c94385ed10b64ca429f432d8a0206ec043883f119e24a49804165a0e2059403d91cf20c1059683883af00ae412c3c7879b21364264336850d061e4a4c38292ea81af20d44be8855107e233c473883712fe20741d783eb02ca184406b800c84573d84838908300ae064c196807b00ea41847ee823104f619c48e790912612426c3c4909d0bda023441e8839126e25cc443887504c6037c11551cf84f6473a373c3af0dcd4a66286830f25310cb6196856303b10cb67b09071065a420a373c27b26710cb6825819300ae007c373909125da0cb484c878321364bce18792f2865b14041d7832d0a7a248c493892112fe25944be896911c620ec42a83eb011a021c302860d00061cbc19f8166a5db1934325907f25da4262373c0572096064c1d786e7266e021a99cc67125864cca99bc83f119e239c949878f21354cce18592e289f30edc999432986523d8484984f9266b0edc33b933388160fca997c239231d4cb63bb8336a5bf06f404f5295866e067c57644f986523d84849908309f21e9c3d187910f3a424484e909b213219b427f8705252a412c0e192e120c201ac96b88e111ca237c4bf893712fa23544b4897712421d7496f809f082e41fc32284c50e52201429d52df8056011c90c907ea52b19b41d780692526239449b89770ec60c1c18992de89f31a7494a44f589ea15cc27c5295a1064a5499790712666424499a9061013e010c80f81b3264e1e0c996909aa61301ac9845335a122420c11c867904e2027c19780470086) (q (ReplayFast.packedGroup 6 0x8e4038884321361a0c70c904b0a020fac471876592ca21643b292f29c33407c421909b000601c49ac48e1807a480c8bf89ec9087000c27f92d711c2237c4bf897d1086248429e84bb0992131c84c907f0cae0ed402383e30872000c07a80ef1f563f7401a81ed01420302485c68304dd2356038809e878f14c4838901f02ca420c33280031c3a3864485904b038a475483f863b251e418413e929524be00f41d78951129e25fc4be88d511be0f1c1e483eb0996130c94bc5c5085e24662b789190a254a5613e92cd011d4a3e001890b209601bc8419283247748ec7ee528381de000a91dc239090e09bc33f9096a3ab000c9538415264d242e838901f2106000c0808f612136242c83091a380e2463a485c16504fa242a8c7c68325e93d861d792989c3f259442c81629217059497d928326ae426a109d1f311c1000e0b28f6104260a1c838800300be4d04841400382ca3d84109827f20c208e4001807f01af1a14137400382ca3d84109827f20c208e4143907100064dac82540039ec206740b290830cca0ebc7b080d709f60fac471896510b2237c4be8835042609fc830890b00ee3f740438003250d242e0b290830cca0ebc7b080d709f60fac471896510b2084c13f90610472387c001890a9c3f3d840b290830cca0ebc06b84fb07d6215646f897d02cf20d404340d782ca3d84109827f20c208e4143907126d605947b090830cca0ebc109827f20c2412c0b380771fba035c84881a50a020fac46f897d040a20d442a929a81af059482580d7203e3d84109828720e2059c0e692c7213218e48418665075e09fc83092c1136f08e48c74167a09605947b09083042609fc8308239050e41c43438167212210a494b834f04d5059e7b0819d1ec20594109828720e2035c80f81cd21060ebc13f90610a3a426c94988e312ca216428682390d0e386c4db8b07084a138c028826f04d6186418383e302ce03fc014814b019316d406440d7a106387c06b91a32135035e0b28f61042609fc83080771fba065c28680d6a34705947b0821304fe418411c828720e2463e192868304d9387e7b081970202059484183af042609fc8308239050e41c428e909b25261434471896510b2242e0b3883d860e09aa28ec23925b50ca6382876312ea25944aa868a84e7261448542139ec209cc830805d02ca09cc830866706520edc8c7821321223d848d1901f23aa412c28e8521247641fc70f8957126e20f4926c1b7011948ee0b281b7251d4756139906102ca199c3488f61042642440d2935ca3473d84109909104e641840b2866726724d32139c32904e6463c27d821321224d3c7b049ed875a18ec9554329a31e13ec10990911ec20594343908308520ebc332805f07d6239446f893712fa255c41a9329269a426480f925f240618d483f83b500a24a52139d18f09f6084c8488f6102ca41c40dd91d50652015c02e805b20c2412c11c86850a46426c139830726c64a7a194d07123aa0edc10990911ec206ec0b2918f065227b428e85230a42426c331928f20fe4d7470fc05102ca387c70d868f257a18d431c9095213213b41f1884f25f927b68c781650426424483891d51ec2412c965909b13da1a041db81bb23464d440b2928f254a41fa8d1cf61042642440dd935c93db41c411c906106921ddc4f64329a0e2475410990911ec205948c7901f269a20fc46789590652148c9a94329a31e13ec10990911ec241c40b2901f269a20f449b888723aa412c965930f0652426c8308307047201fc8d151d5842642447b081bb02ca463c27d8687210610a41d7866500be0fac94788e511be41fc49b897d12ae20d434792bd011618d484a92f72539463e7b08165231e4b6491d909b0cc649340df810b266e01f499f88c120c20c1c118805d04ca2224467895923a94cde0b2923b2136084c8488687210610a495dc4ff17d5493691d909b25b2463c10990911ec2407c9269083267e418402e92d91ec2084c848923b2136407c926908300fa0edc0b293492699493602f92d724464d3291dd2d9231e084c8488f61064e493480f81bf1182062c02b807d00f601d495d908324764182926d18f25b2084c8488f6102ca4cdc841868100fa1e1c8f1909920c218e4333805d0d1e49349a65337836200bc0b292910c724cda96cd04b1ec2084c84881a5231e4b64830808d02ca199c41f883d119e24dc4ac88870d1e4a8c31c9347a1364cde3c39098a5b3084c8488f61034a463c0b2868725b2420c214850117d54c1e1d79346a31f084c8488f6102ca41c40dd918f076e4c1c830866700ba4d9484d8681266d4d967b0805d02ca4a063339280a66f0594947907f266e4d764ab9355926e20f40465337a122059434792a50c7242643c0909d0c0217b4502528f80664a3c901530d80fa465a965c50325954c1e8c7930380fe465a92bc4e924ad4a960b2868f257a18e484a9099255a1a944119096a31f084c8488f6120e206ec99b908284273d840b28213231e13ec28b85192136412c981929f119e20fc42d92a4a6070c1c18992f1a65e4182952c19d25494b2e18781a3253e233c9aa529f8cc647728c7c2131ec24c349a0930d04263d840b293032096463c94f909b0cc64c1c03e816511820c1c191906104624d74132529fa31e084c981904b00fa4c347b0832725e24d928c7c2132606) (ReplayFast.packedGroup 6 0x9bc9418fdd02c6424403381650cce08c4308909b0a0608140b4885910b625944678885125225e413393010ec209c484e5095a0964184189909b0c23000c825906104de019c135861107fe41fc0b1909101ea1e1c3c68fab2132427401c84c50bda48648c2854087930f2490c84bb1c3f4b1484c4aab80e646624acc56f06c24754499485780ce08c4979927324ed18460b190910006215c0e4901f1ec20404033826b12b2000c039928710b225944428aab00ce09ac001807302ca199c11882670552184242bc00300ce09ac039885715570c4c84d86812351215e0338163212209ac4ac800300e60594959809f203e011c83f83ad0c764c520b1c00300ce09ac039840902c6000c959932282c7000c0b18f60903f0edc27d83f082c7000c033826b07c2426c18982310006073c135840900e64acc04f80f5203e00ac0238fab020241fc10283ad02c64a1440f885684df412c830806704dd25661db8aab0005184646d909684df1844848904b04d60edc001816520e2069c13790610462199c13e830b24ee2224467892912b2480c347907f0c6a0ffc29684bb0a7a2aae27d85030672426a137c23904d61a14001807304dd25de34283f30005213e01e89ec8c23412c308884e91b719f48d446118006073c13583e121361024039861104620c4c849809f203e00ac023804101de040483f8fab1fba0eb49428195040a387c4104611800609ac20480730c21213e0b2800304d60f8484d8663081225dc0399071252a18468d2906087c310241db8517067109ae13583e121224c9400188db2096059413581931c36010c08586110c6a18e431b863b2132425483f84ed076a052c1f1884f08c645a2308c8db2096042c001806f02ca420c1f090910c2209ac0c98665075e220413e9071256a4b52440c6651102474c92f48db87c242440d0826a8dcf194c97b43e187c2059484180031556407c373904b1c3241fc3cf88db21311b9e1f086110dce420a1f0c61120e209ac84183e126392196432836123ab250c4654611a0c2000c038861121052c56165814e92ef000c0b286390c764264953907e91cb01c428e48df919e2222138c6d90dde425a135c26b02ca420c33283af00062c548488271039206f4838904b0a020fac4728937110e237c830890b84fa4c3a46fc00300e208e44858003162a42440b2908304d609c40de904b0a0219941d783eb11ca24dc4ab81c920e2426c985868884e309c40b29083162a424433283af12ee4754825850107d6237c471897d12ca248442c853f000603bc7ee82050bda05a4967909ca3ab25dc0b29083162a4244001826b008619941d78e1b00de042c95a83eb11be25f4490853d0a7e12ec900814f069a23048cf85d90bda03d484e91690f1a318e2b9852492ef09c40b29083162a424433283af20e209f44bb904b0a024b0c9874977a0e2420c0b2827104fa000c135866500de042c440897d129e1a42440c231075e220446f826507d60c1c41ec4fb031909c6001906100e205948418b152122199441e851d213613fc96b88e5126e255c4bb8689000601c428e909b02ca181c31c876321320c1c138483d800601c411c816521062c54848826b0cca0ebc631904b0a020fac471896510b203bc7ee8205107a05a2631c00300e2010c0b286871c36042c04f935908421ebc07a83b50cae13b490083e30b6a45a258ac26b15572aac84148d58396010c46a4aab8006072c0218aab20c20f8483886e7209601bc08592890a9e1564460834d029d0f861f0800303960594332827d0d1e253c4be8881261e412c037810b18c52aae00180710c2303bc91d43e18006059431a863b0c210f1e0f680c084d70f841359061078e407c8418003162a412c0e18aaa962b059433283af0a020fac46f88e312fa259449088590a7a4bcc2648313268d2aae84183e10a620f1c80f80031c36475484d878d0f0e427484c84c901ea18047d585ed03da2c5498c8aaaa3ab13fc96b88df12fa248429e84c921321e64980909c9ec303bc7ee43e1878e4244135906121060f8482586e782ca19941d787930f3e426c84c87050a1a1b9c94943e1a106407c1f090990006386483f88db02c9386602384152511236e31c866510870ebc01e84cd07921d9695c88da87c31e7c1e3426b878e407c0b290830cca000c038851d213609ac84884ff25ae239446f88e3126e25f44b2895712ee248442c853d09924264138830706464bcc8254271800601c428e909b04720594138867f212e4d2c3f386890c0e1d72135c3c72106000c038851d2136059433283af04d6412c1f0929284d7000c0388239064609aa1f0c8e5126e255c3cf90990c721a221e3d083078e1d94830884300060594838827d203e0f8484c830105b202745e143e182ca199413e869102ca199480f909104fa238483f86570006011c1da9309213625544b289271ec238641f04f61813a000a3b2d083078e05948389091203e19941d78003047201c48ea904b020214047b083eb2136238c3418764a3ab000c0389083078e0594848866526b2426c27f92d711ca24dc4ab897723aa0c1c3b186070d1147560018e1d80e22b0e11c826a9087059484890711086418413e930921362b0c3c0909d0c0217b45684ac3a0e2407c84c830105b22b0a70cc4bb0a8217b492e484382ca407c33283af0006)))) (q (q (ReplayFast.packedGroup 6 0x58c009806f0006425484b8189031a0e944c2800a82072b9470d40e188f211f4572908a8017080c0218041008e00ac001800b1f3e3f647e8844522aa15c42be81ed03f6119c5b6400b88f211cc23d90871c2238547d4907d203a417c05083ad20c208c403188d311ae20644248845020a040c00580e103e207bc15282a712b1425e04b8162a12b01bc8d55083a2fe480a0b1c06f2356058c0019083013d4246901863b007a25448c89360a107070c7eb907f88f241ba838c7a5211d41862229206a0971ecc38687b0a03f10e4222844720fa42247eec65307bd058e03791ab2512027c0de800301ea3ebc0b14991867a0c0480e8fa913224232582c6eb1c35058e8d5800302c626165728b0482c7000c80f816308f23f547f08f9f1fa209f40f68fdc82c7407c4c2897703f616d41ee84791faa3f7c7f08fd11fb219c40b1501fa0be421c842901d1f5209f42f581ed1fcb2fb47eece1f16593ebe3758b049f5b03140144fab8216494c0c683a50baa45527d3c0a103da00d4060822d10ee211a7b0c3070efd387e2d581fa960b2c1470dc47908ee3f92582cfdb08fa422a572c67f25e926460f682d916a126164c290211f5a418c84f81ed04fa2cb24c2c5eb17da2dcc4c2827d204607b47d74985a03207b47d3497f8c76497a4bec851001925ee34283f492eb19dc1fa419b83364caa4b9c1e322d1259e333929492cb0174916495d835a4c824adc27d2449253611c91a6811f0ed4047494b876a4ab24a4c3af2525250e0359332928308bc8f249378f6e47ea3a6c7bf0e99234624991fe8faf1edc3eb4247845e091a0f9c1df03e50f0e1d683c2878b0eb41e243cb875a0f2a106c1e10419099e118826687d70ebc1f542638462098a3f9c7b90fe51fbe3dc87ee8fdb1ee43f647d38f6e1f4a3eac7b70fa91fc63dc87f09177234445d487191a221c2433c8d110cd24164a189049223250c4a048fd92862442478c94311f9233e4a188f09053233c414483f919e20fa464c9371191209649b882491df259c477488f92ce223a456c97b115922364bd888c919726144654821930a2082475c98511d5241e4c8890691672644459493592ca25d243bc96510ed24064b9890090eb25cc43a44ad92fa12b240cc97d10311a8e4ae86a29267256c3514617929a185a498c94b0c2d24be4a486168adf24d42b7492d925e15ba495c9310add241e495856e920b24cc2b748cb925a15ba256c9050959232648384ac86c3232c1b048c7918e0d82462c8c906c120864628360801b2084006481990320032412c825001920a6414800c92ef078c98c4969839a4b1a493c06b25c50ce61db8338860b0edc182488984724952129c23704a5221611c92288c871f0c91c42458c86091242dc3b923e11f863df87e090970a0c902481b876a47d23ffc07d237d1ff603d91e28e2f01f48dc411583ce0452149c7c30e2d08ee11d82928ff31f043fc47e38f821ff23efc7c10ffd09b611c826c886f0ee421b41f983c607e20fdc1e303f508060f1820084a308dc128424d846e0932127c237049d0f761da83dc87c70ed41f146af8f8a1aba3eec7bf0fbd1f6e3df87dc8ec31efc3ed43f5876e0fd2164c23d059112e61dd84b8849708dc125421783ca085a10ec1e5043908560f282148e931efc3f143f7871a459a1efc3b507bd0f6e1da83da87e31a0497743c980f64b821a4c077117d09ae1d3874884cb1f048fe4165876a471a032c06500d63f52047c45f07bd000e001808f210609ac0328f6081af05ac014408f811e000c06b8165267e41c44bb84092635086e165926482cb000c7b09061000605941ff907f081242440478063035a0f2480f4165811e0edc00180d700de0fc428c9091037241c49599324811f086c00180d700de469410d83b70006035c03783f10a324244047826520e1023e0019061011e018c7b0408fa0c2086c1db800301ae01bc1f8834902ca09f427d91eb2136199c0478889119e4772132c00301ae070c0378e1b013e4acc0238041203e41fc7d584c703da2c1498c8aa68437000c10d90610d0a035c03792f484370594333821b00060ffc83f863b0812424406b876123d6426c132804302160f240318fdd07ee13ec8d884bb098a053c84c82cb05ea41c413e881b068d0fde06b810b0006010c1db806f07ee494c314872f81c600a21e4c00301ae47ac84d876102ca199c31d929520e203d47d580390eca035c08580030086059431d83ad079109960b2866700060ffc83f863b0812424442c901e84bb199c11892cd04c9086e18392f100060ffc83f84092122035c0b2866723d6426c18690710ec2086c12e91b311c212ec262901f2132010c08592c48437000c204909107fe41fc0b280d723d6426c3b0830d20e2199c183863b00de4a0c42d901f0086042c46084fb0a42086c347895512ca249c29e84bb098a387a10dc3070006035c037919f04063f74186907102ca18ec70d825701ea086c7d583a901420d4c57280e105960bd43aa884b213225fc26289690e5d216e001840921220ffc83f81650cce18ec42cc765109d1d860b2866701ae000c0de81c3203e41c40b1c27d11c1035e00181632096035c03490830d0a01c497a46118eee1eba138c4092351035e0018163047209ac03880d684df0ffc8d44163a096418413781632122068484a904b20c2) (ReplayFast.packedGroup 6 0x481a005c00b0082102c1038fd51fb60194338800b08163f6c20f8fdf00060c847e9850108f6214c1f543218006002c20f8fdf0bd6105c7ec840b1fb601bc28580f51f3e00e422283c5037206b47eb8fd111820c849298fab064e45547f485710afa13fc2338ccc878b01bc6b383c50976131c7e880431f56042c0a589b913762c440648028878b15048c283c48a17064c0de8fd1007a131c2a0892312424644907921925ae3f9c3c18fe888f717ac0d0853e878f00f40508445078d081e005804108161a42020c00b00060104103847b1faa3f847ef860b082a21647ec447b840e0104005800308f6257423c907d210e18ec30580f503363ea223dc41522cd081e020847b1faa3f847ed860b00ca000c2f582071fa60684280850a90a746b4471420780de000c2f58e1b15463f5c0e180f51f3e081c0d68fd111820c9c7f492d70dca483c6b48fe2840f214c7f492d709fe081a429c327118206343c38fd101fe3f9c01a81ed0992214a551c06f000617ac005827d0372027407a8ad11f3e3eac7e88e1f03da2a8a23dc0410006257402080030c1611ec001853108f2425484580f51f521b9484484470c6e2b826b4c94f12d12c1e1b381fe92d318dc3444041800601cc02089691fa9010600583ff000601047f08fd90cce216631d80f51f3e066e3b280c28207019c4854041801601cc2048003160e010423e91990cfa428a020c00b07fe01cc20480030082066c07a88590206018c23e91990d0219f482690b91f66068410283130a06030c989816890b301cc07a83b710b2010c460810b24a60c848aa91990af615c42be8629005202c41b381ff24ca480417a84ee90b301cc23e81032332199c31d867d10b2409a6b2c9510d112e1e2f581ad170d066e039800303860724031847d23321a0433e9027209a42e418985030335214e42985408083002c1ff80730082000a5c3d305109d2d4633e9198960f002c1ff80730006018c23e810323321a0433e90b921022d4483c4b0589921502581d19112a21812576c3a9156b176c8aa496988fa466433e90689083255c302410388fa466433e90aa814718ec12e404188fa466433e908080170104001800b00e225ec0818fda8083002c03888bf001601c44bd80a30006027c01580470082010c23c908720fa3ea406184450142235c4229097018104d609a8114833f18e434740c380724182005c00b160a030a092c64526c1002e0618b6d0146002c00184792092417c0928205156a067c0d0906f0f4e4212061c8411faa3f84333800b1fa6019c051800301863f6c092827d1fae2bb40ca81a11fa23f7c95989691fce18e43c986891fd2253c907894895db2c1c28685011fd21e4c7ef433989c64c7a061c06700e60ce47f492811fae03d4959809f1f3e3f440238fd9032a07b42228aa701862c0a420c0a31c22002c00180f508f24124843905f1f52199c102812504fa41bc55a8195034240748428043256625a480f908d0c722104570c4951202254c3444ab5956a2b8410a8257074a2bb2092cd65024a2b245f58159170d35965648beb02b62f32630c071117d317e1b1833a9323011c32683de8d231a44001495d88f2417a420c5ef20e1182e3338671210d028e07a80a28a170fac103c8e3235a14fa092c3a50429048e160811481c3157498f40a38326002c00180e112ba072c0e78e110c1635a46b28f9f1fb23f4c7e88fd71fb6028c7f0879b1fce0c0416c84cd0aba3182061c5b503f5028e03481ed0202111401c91a720c2141428588d711b2211443a88510182030c092812308e2028c1c184cb059e15bc4668207044d182e0018e110c1611e47d4460b8006002c070895d039638444c883ad213a01840508039088a11e480e90970202030442088451032235c3059210932311e483e495d81c2002c001895d1f3e3f647e98fdf13223f6c034850118be469e01c866520c24b241f551a58b5a2616278858308cd2576001898512b945a62be85fa92bb384400180e112ba010c23c907d210e3ea484a901f0072418446b890109292576001800b01c2384484e895d22cf11e4842495d88f241f48438fa9203a00e4830918312b9427623c9048a137240446b4b73861609f45e64b518c76259a070c04701c23e7c5b981cb039e4a9c7e88fd71fce0c040f682d916a225dc0fd85b507b92dce00580e100063f7c5b98c5f9fc22c165b68fdb160a000a5b9cfd3032626447ed80690a0219941f588e3164b46b42f5853e93233f4c039833912f63fa47ea83130a0631e41a7833681c30384001898596da1a46375908a81c3011c0018e1101c2072c0e792a708f21a42349c2170af62612348c3011f5241bc80e908d203e264416c81fb0b6a317a302c6930c0a1a42070ce110016000c07081c916e6387c84d84792092425c1028b24a137175410b50979f5207b480e4b738006011c23c8fa9212a2dcc80f81fb0b6a32d25b9cfa9212a40740f68b7281c3000c708909700e2038284cc94f0d11425e023800b03aa3ebc0018e1108f24124843906f20be4234030830b04fa18e412e50958bd64212845c47d08f2422a7d7c4ed22c1384603991aa96db01cc4ba4985842a085c1b6836f0afa04548da48498bb6087223dc479210d07c621a80b083df384c70b858c82c708148234105888a4842005c00b000601bc4ba8fae8017)) (q (ReplayFast.packedGroup 6 0x3e640d4808d2516255c411508d809608dc047909522460edc8a48847228a198417380351f32423480880a700f200a4085905b00b60224945895724061a3488c8639213a4532846c0351f32016404782e70112012c9458957211941c6154895c811f45244239145212a448c01a8f990066446401890b50cb6023c899802f208600ac33082e7213a453431c868d08fa255c808928b014e01e404691cb033a41c2047c3f9011d427632d909785f2094284ad149090e11dc80880ed226542368a48847228a1984173824f0c6a1a3a845c64d081e023a843c0511f5d023e026808ea10b4d8490885990952420622888ef125541c6085905aa0df19347ec50698c9e418617882509c370b5c70d505f80fa46ea80fc64924213f6e3008bec908f0b9c4238bd89c37191c1234847908e42d470d80351f323f6c7e6802d203e0b9c8a48089106e4644082905f223104163248104a0bf0ff423b9122a04f10cc35748478c9e4524127800f204e211c87350278c9e093c027904300a6446412680351f323f6c7e6802d203e0b9c813910105e641368a690498c8a13349b088dd107e0222813d1490cd6410c88c8fdb1f9a407c17380351f320cf40d79027106a229c033905b0dfe44cc2348477088a448c565927d03b5409e01a8f99005a02127edc6ff1fb5407e01a8f9900ba01648738349202140760db913c9fd300d40da8f989fcf0c2c5e64fdba266452423e8fd581d64042582c66b00ba0aa4044922b04c50b9e8a482e7160a4514015800f006a3e6442390e704ee09ec85a910100a6013c88c9043108e439c01a8f9900ba1e9c89e81b1010e20dc8c892190f3a45327e8c0351f32065c0d8905b24fa44f2423c3492022121c4239122960b003c7ea912308ee121c89980f320210c7e9b3914c85cf45241738fcd006a3e64582831f228a3f4485a82770502439c88083c9033a416a7e8c0351f32193c1288d6920b622fc873827b1fa2440245fc07b117d3f4601a8f9905e2410c0d887a7227935a601a8f990346065c88082f120850c7e01a8f9904fe0a1487390b5063e35a2582c0351f323f448918b0520223f6c8a2827f21ce3f9603f8fd29fb700d47cc8975216a09dc873807f108f11f44234fd987fa0f7a582c0351f3200b47ec91450dfe44cc1a490e704ee017413d90b5010e4404327883b04a246b417882f3208645343d387a3227a453c2f48b049fb301e47eac0351f3209fc8738fd38d0a4bd27e8c0351f3211dc899848720221bfc8a2827f050a439c85a80771ad34bd430c824e85cf00d47cc82e7216a09dc8738285228a0d2433c91491ad24bd27d9c035033a3e626b4d01100fe35a2173c0351f323f4488082e721ce09fc7d94fd1806a3e641438fb392ea4512173cf2d1e520b9a18fc07f00ee448c243901085cf3ecc12792670c32186c17392f5003209b411d831f06fd3ece177824a9f5746049084fa98f3645327d3c03d05aa091a033c06706164d12708c5191c212dce486892c965b19641284877807e21dc1234b158ae214a2584c61923512a9e0b78114937701bc0e1809e92eb193c1274877a386254492f482b807e19240e282d511ba20ac1234847a37a44ca0e2c4c726c1030632d824e806b03ec077901122662dcc58a904301de40440e2913d01f603d48998fcd035a07b42f58479224603044dd905b006a0814423887704510306077901101f644cc07a8fcd038a44f458a9043035a07b42f58479224601bc4dd8035108e46b47f280c10386440413e853f228a13ec4ba40c1954e387c5844035962a410c07a8fcd006a03bc80880a103da03ec89983c70182446421c804702ca26441ee90b5228a25dc13c8b2c9f3f081c2808e19a3a2238a5c3c101014200d4109c3af0426081a0e2c0ef20220714204841b1593333489141c5962a410c07d80f522663f340e29101039e2e1c8a28ac9032a416c9448e19008a446423490b5088a09e45f34ac9a0863f340f68ac9154e09e40fc90b5071e1a4e022824a838b2c5482181ab01f644cc07a80ef20222e1c8a2827d13f22b244fa8091012e0714349931720b5386e37f913292fb00f41d6810112fa049a6b4c48722452e1e3d0914f162a410c077901101ea3f342f787a7220206ac7d38439088a264488c4b15970e448c0398043162a44f40e58409013d2e1e0778d6920212c56077901100862c5482d81bd170e448c6b4c0fb199b11e48994b8780de14c407d809f137744cc077901107fe102c8a289bb16e52c5658a80fb22652c5658a914501de404423c912300e64cd258ac0ef202214c458a847922452c5624880ef20222c545b9d0e7110a11f48a44b1580e62c541ff89ba962b09540aa92b3162a4402094c8d910a207b409444e589ca053a58ac33716e52c4609c838f0b6a4542570c63d0d1d26ee8999119227a26ec31d86670d1e25448c880c301ea3f32551c03f26c2091c25d8b14937709e413e90b5220201145c3904305e2092a4aec66704fe098a237c05d04fe4d32234c4690aea11ba397c10b0e5e494a460d0830185216631d819a840f01a498340658e0a48643b1893511b1002e10380651fb6002c00188851c35214e1bf80a98d5202a2348c2a10c17225c462450b8216475a23dc2c70c850f1627683e286431ab4054c0a90475081e001800b00e22b948458065801601c48cb40418886) (q (ReplayFast.packedGroup 6 0x5a4027906904a2440419682eb05ee042c10788351fd2242c045420f8216023c04282a721ce19c401a8f9900ba05a47968f29114e483c49383eb060e13ec0c8820f04220dfc356927e863f00d47cc81690dd2250c18f9043009e4774178914d04a218e445e431f92861ba40478085054e439c01a8f9900ba05a4017808b106e0c7c179914d0c724a4218fc0351f3200bc8c8831f04a2012c8f18fcc92871ba40478085054e439c01a8f9900ba05a41968943208600bc045883723220c7c666863b2232014c1274ccd82d200d47cc86e9065a250c821802f2521250e22a8169010a00d47cc91dd0216453431c9291121700cc01691191f9a029c8e546e9806a3e6437481b522011ba601a8f990dd20bc40d490428dd3064c7d9905b0dd2423482146e988aa00d47cc808f010a0a9c873805d02d2013c08582510c6a220222ac0351f32021403a905b033a021403a8079224611548a2832d011e0a9c87386e9006a3e640428079224611548a2800f02d2094431a88bd8cb6446401992908dd300d47cc867100ba05a417882f3208645340178639213914fe419856e89d3123422fc82f12550cb60478085054e439c338905b006a3e6402e832d220111560478085054e439c03c912300ea416c00781690c9e09441658d6908aa44044a1830b11791156007864f010a01d482d82511ad2021403a807902d21e9c1a891f482d3021404782a702d2439a153c07715c905a604780351f3209fc8d84085806a3e648c290e7010a05a413b86e9009e42d2116c6670d1d05a601a8f9920220164153911900660224945895708aa05a4901914482d300d47cc901100b20a9c88c8033011205a441b9191045911560b480351f32404402c82a7223200cc0448837232246148738667228a08b601a8f9900661e9c3ce913d243245320b4d101006a3e648c290e702d206d4116845520b60c2c5624455a022023c8a48169006a3e6488081b5045a0214085901100b20a9c88c8033011220ec8d6807d031a13ec28c913d199a14fa116c0351f32404402c82a7223200cc0448835114e4614873808f060e4d1433391b082d3440401a8f992022016415391190066022441a9311114e4614873822d20b6250c185832d1216448c32f9145032608140ec8169080e13ec1f7422d832600d47cc901100b20a9c88c8033011220e443a88372322021408581c1227a48648a6845f08aa4794666822d010a07ac2748150999b023c2f585ed22661bb48a7445588be00d47cc901100b20a9c88c8033011220dc8e1808505961152274c0351f320a9c88c8033202201640448837232248448e18085009e012485a8fcd017e482a22fc2a72232021432491dd2169115612382f921690a9e042918521ce00d47cc901100b23c9c795805108aa1ba4274913d0d3e451422f90b500620224152c63d0062199c02c8837106a470c4538941048e25749a282b507060a941538ac9903a224414f445f810a014437484e9227a138c22a8fcd2022196c8e3833908be2b22374c085230a439c01a8f9904ee09ec13f90b5220241a48a244e989d200d49268f9889d34a2c4ab86e909d24512374c83b235a11547e6808500a2404404780351f3219cc326908b226611e489183fd263e12ec8dd83ef00fa13ec82d81a50a7911568c290e7006a3e6422a9145202209fc80e928b12ae13a68c290e70cce00d47cc827f010a014434786350c7a18e485a90972299115680891f1010a193404780b300a24c7c1ef84e90dd21934042805107be3f64891901108aa33327ecc64d010a1a7c047867300a20ff498f84dd1fb215f48dd83ef00fa14a27ecc0850c9a01441fe931f09d23f6404780b30dd31ba42355205805e07128ffc04b049d021682180351f3247fc88081af230a439c13d802f20220164042928b12ae023c3758605228947fe82191fd228a46148738667006a3e6413f802f20220164044928b12ae480c88c868f0c6a18f431c90b5229a014c8c051678cb6459a8fec6eb011d47ee02790689547192455151f5a246416c89e852b0a022b3a8f8c3fd081e2b228f2c0351f3200cc25d93608e231c4416451e3a32200d47cc802d049a0c7e31a865b0cb20c7c88c51dd809e196484b51d5922e143a8e9c04d07b90ce61fd8338a3a318e401781af2521471e32d805307c5216e055885a9083210404651bf8cca00c48dec63d104546e611d837ea36b0dfc8d9c6ad047546c63759144a34f00cc0455185811e19fc80892f500fe452689184790de244ca420d28b108142e6950901d805a211e02c808885cf042c178814e811f461485c905b011e3f348a48847228a198417380351f32469c02b805d00be439c0469123236244cc4609119203a14641fd897aa3631a1401a8f990e2e40728d3c0351f32023c7e6802d05ce022285cc0351f32023c7e6802d05ce016c85c9185a292211c8a2866105ce4ce28c0c2f304a1459e029931ea173067404550ab80b600b484ac957251602227eac02d0cc2208e9508088811f00d47cc808f00b23f52047d095108e451441190b50c7a023c8a4866105ce00d47cc909da542022a84ac847228a208c85a863d2292198417390952542427284ad095224600d47cc805b00ba416c87381b7227a1464986509d811e0b9c01a80891f31423601a81a91f31208e84690432292211c8a282e7006a) (ReplayFast.packedGroup 6 0x322488b8faf0a62154c91684d2a22f0cf41a782e1056a31aa7d7c7ad0f5e200c379869b263e11a42369117092210b498485f08e1b323c2ca85c303c23ebc52587d70e1a260297ec62b0e9d1c3664787b71912293424f846708d210b42c1857d086a1b1c48380290e9e12a4048870d191603f40bc80790a5d292e358849f08d1042689e8c1f0dae042435886bb191e24de2db83931026464a36bc38b0706323c628835f8b6e4bf2084cc8d0b26170c60f913d03c2042464785b7072645f497b92fd03fa02cc08b8c511912124c217845111d223b447988eb115a226c49d86d7120e0d7c52582a08daf170c36b8937149709045ec493785420d6c17146d78e3212fc3ee88030be114163b785d70fc504266468c1f227a10bc0844213827625da084c7b70b26170c5258c3b073e0a3c24980df02122014648821311224c4a109c1e110d223d4483820d0916129c0aa85051916175c2a9876f0a51042606f8493051e0e7c3db85930b86078449b93111302262443488f5120e2074477820d09161234084844d08a201a436b80390172084a98ac139027632243928c50a6272f6414f829d0166090462892c7871e4b1a988c59322ae24da987c28f053d4c362548906a61704ec2785309897a241a982c0d501f94c060bc81d8a5ff26543f752fd82724bda97dc0cf22f94bde1c99150855f037c36c82aea5e3033c0fd52ef8db2456c3f952e38d760a72970c68304d94b6e44e8890a5b301dc56152d587e225ec1995273a4e6261a967c3a30b9e1fc2965c5d30bf94b2645682dea58f04e40fc52c58caa093a961c2af1f6612324c6c3891fb21c94433898d25254b061478ac8a57b1c4c25c52b98e2a067a95ac81d11220a7244ac07b15850a8e1c182b5067e090416e889505454ab632a824ca5571dc43f152a7851e473e12b88c58736078446388c5116e228c8e752a590de2292950c25705554a7e16981f2a2f34a4c8bc81f2a53b226441881f2a537196432a87488fc31b243f05299912a0b9247ec2e1115222c440e88fd0ada134a94ac2b504820b7a949c6bb0b3e1f5a947c39323254a1e2e9880f0bf94a162cf8936a5070e4c0fe4895915a2252940c725213949fe08b84d0a4fb10bc2285277894a17fa939c90d09a549764128930a4ab15548fa5253893a3caa926c3870e4a1f4a922cfa90a2548ee07780b0a4731404245522d8952322a2b0c56123e948ae2be846aa453194c98f5225a3160c62911cf99089947f618c92410fdd47d640b9186a3e310bc226509d870e42743e951e98cae0f7a8f2c67f04d9478e2598114902b20548c3513da27a2d7a8e7c315040a0aaa8a7c5cd229d46c609c82fea33f12bc293518984ae0c5a8c3c4a50c014616217848ca2d345a423541f7897207da8abc98b122217c28a7c0df0419453603e919ea2932d7c57a821f173145162ea9162a27b08846465133a4c20a72891c2b504ae231488cc8a3055940463dc875b056a4042880c68107dd439e2e5842f11f542d636c87f0a13b45ec17048fb8fe223ec2465097828e4542846c8cf133141a63a087dca0b724144cc504d921a133a824c5d10a9617f2821c73f0fb9404692287f29fd31d6c3f74fdd83e60b6c1504fd98706166405f8fd1824207ca7e6c67904d93ece41988fe9f5324744cc4f99919e262a796c65904993cae21b858c9e4f262447784509ad313cc2778ccd80a23f725b6c04f04952c96327824c93db09341258619001e4bd24a1c5ab03fd242e02e86710116488c1f548bd837a494a374c1b3098e00f48c393608d5b193c272c045049d11562058b6c865b042c0e0804909c90c7e01f8e1b231248620fbc04902a2078c0fb858c852f01d48ab42958ce2098a0cfc10d059105a69458957033d038603a91cf0321023e31e8031106e20d48e188a71282091c4ae8383051e0216333805d12ba0c7c9a2403582d2021406a808f0d9e00d47cc8f271e560a9c873805d01c242d40188089106e20d48e188a701d63f348fe91450cce18f44a0895d268a091c14b8295063f0ad41cc82f79042227c157420f80f2236a070c455011e0384891867d11b646642a7820f208647748a680351f32023c04282a721ce0174070912308aa236c17b91450c72199c0278169227a1a3c4a8919125ce446432d825105e21eba17bc04f02d200d47cc83fd080e41a488c913d22020bae01981bb25fe4862107c45501c2448c047867d010a466427d88db006a3e6415390e700ba05a4017820f22320bac8a284071fa244f404584c723d10bae01a8f99005e023c04282a721ce01740b486670c76084489e851920b6065c84e4211805e4d3491389ec841f11540709123011e19f4042919909f6236c01a8f99054e439c02e816907f20fec899913d03624d34592883a81c3023c04282a721ce0c7c8a2864f041e410c070821105e6453412780351f3200bc02e816900a6412488c421181c200d47cc820f208600bc18f91450c9e023c04282a721ce01740b4825100a644643ce904c81c30c7c8a2864f01c2004c12740e1811e021415390e70ce200d47cc805d041e410c0178169220206bc0458835241e0fac27d88a7124e0c1c41b9191065a0c7c8a28455031a076c0709119024a3ea2070c64f00a60382092c4cd0249038620980e0841f0c7c8a2864f011e19cc22a80351f32021415390e700ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc014804f1d2502de016805d011220d490788a7106e08c42c58579016611ac0f181e500f201d47618deb075e19c449383eb02c2057c5c48b21016e47ca209c5590851023e4e88d1d005a102c66e81dd1c5a104c78482850c7a396c72b805d1faa023c0444e5b881636be4118d868827102c6c384130692395a209ce2d1b5e3a844e88d1d04ee274468e805d005a102c6c381e5011220d4453920f021207941fe84131d863bd43388927260e0fac1838deb09f603826d7c9d11a3a00b42058d87020a23741a4883f1cae01746afc2770111274620580ef1b0d102e0f381e91b5e347472d8e5708fa11e478e8ec3076e19f403991a908163c2404c8029046e38b46af827913a1396e6d78d1d110a396a749c1ed1b7d101e1e486790b02161c03f851d2352466420385289ccb11e47614e5b88fa3c72724c6eb1e1136be04080d50166124407e4d5f812e02746a2c627235134b672b827f1e112e0684d921096f708845cd49c98c6e09fc346482383d20794411419b83d207944e4819b104701dc073419b8af2160437d86f9139217fc37a86e501de2e040f1819b1a8a3b8c76d8eed1c923b1c016866100ba2f842f68ed51046194c5bd80791a5a01446d781ed165534b61fd83b503ce07a4014862724524d549c24b7b83d2079475a80e7237e003c12780029047208c749419b8b16078c2bc819b1a9a3c6472985ef17c209dc7138655049e014c02784671d3a36e422281ed16f5066e0f281090336357c79a8e650cc223045f084771d6217ac76783fb1e05066e2f78be104fe0a1472d8d391c02198432a9325049e397c0298639033639025c0c5790b0217fc0f185871a1e34646968cfb19ce17bc9c38be104f233dc32a9325049e4da469280531a0a33bc26684f703da2e029c3c1e903ca0424214807901cd399678c827f1cc93b1e76d827f1c9135f62d1838d0fa9272637d86e501fa27246be8ee3090e3ad41db807326e5272607e85810df215e42ff89c89af33b1c6bc537383ce07a40f28109013202749c28028939307944e48109012602749b9938583c607949bad385138527262c581e703c615e40f481e508ce04240498099013a4dd401493851392124c4e75385935a087c4ec4ec788fa11e476353838b02161c03f8685267e46648d483fb270314742944e319c620a147864d798b1616042bc85871afa362c23b8d78a6ff207449c537d8c4200a2547c501151d4dee1a7817b26f31ddc19a5375a6ea07944ee9377844229aa9bac1e3138d41ce08f907293a3078c0f289d1134a087c4de537383ce07a41da804700514dc640487dca6df1994460536d8e660a4a9b5c1af05aa2ba29b4c1e703c6013c17881cd02914d9e6139365967208845c6535d824a4b9c6da5359802e18ca9abd20f09f64d4a9aac54707e918ae31586cca37f017c8df526580a249929a9c05f07d54d460f381e3009e052a17cc2f902a14d3e352922ea6970ed41db8426a69314a48cc53478cc61a3a0b4c16901114ce602f828126714d0613d93398376022a313c1e703d2189a65cc7e719714cde31186cc921713fc4854e0d9c1a091299ac1e502114cce22592109c1b4d5443e4d059a0a014c0238cf69a0b34140228e0ca4f70c8c93d532b8a2e0cd2411c63b10451d362d783910e99386627f8e1925ad4c9e0a3813b06a54c96179824ca6471b0c3638632a6430eec1db8526a63b194c32884eea637204c1c985b71286464c399874aa63316c405780a70b1a0dac0ff5317a2fa012488b43d1892e0f44215531582fe060c01453138b821ee40ef8597119549f62c9927c8e971b1436086328e771cec3a58632a6170e942ec818504314c262de85c119514bde8be85b70726454402483e3247e1b143a4528f874a05cc10a52778bb205d410b52558bb205d410c522d87421b648af5209874a060410a51498a8e4c2a0b1c5c10b862e92084c10922922e648bd8c8d0b56058c643849d019e387c90485ff0c0215f42aa846b08ce014491450738b361c943eb921d1495058e5cc810922f632348a485ab02c641cc6489209128648b492a8c88a45b323c2cf842f0b9e0e8c3dc8af503c2412464581590952232c435820d01be30ea904cb99021245ec40b8c8ca0e72e64084917b191a203c5cc810922f632342e991490b5649da4a1c3930fb9058e084914902c60e3c5cc917b191a16ac84b8c8915ea250c0678c870b32454408b8719183e1d04647838b2526261c4868a4b19163c9e2a591f4949712a429a84d2865b167c793929282c704248a48b9922f63234525832d02c5292e59680cb009e387a196cb99021245ec646879f23e9058e60f8c5107061c645cc810915ea45ec646914902c645f470f8c8f022e2f64120834505ca22b44c39293190e1274196908714950cb63eb92090b36200c64485550c01058e60f8c511732042457a80f501d62f6412083451fae3d7c0b181a9036e406c1969072a2f7088c57a410997321584084513d8b6e4a3a88bc5b725ed42f609c83009f5f16dc1c988130fb91c367b390a904fe419a36bd17b05c9042689e8a5103c2307c64685c30dae042464385b5019e07ec8be8213022e04dc0958139191e32246288595262a1c3424f8bd90496090400185ef0bd642f48528faf249a292c4c383bd121a135a7d7c5950f6e1f5c4c08987131622b448689110f16) (ReplayFast.packedGroup 6 0x2947168649266a023c76f80ed1d860824945895702be1064784828524bd057e0a58ea1266a082441b9191106a483c0768ec301023bd40af8426841303b4761805f02963a840528e2d007e02240438281050a39f478487a7036e3bd20afd2e712e2057a076c14b1d420294716803f266a023c76f840108063bd47848285041203b4108c1b7011503b60768dbf014a38b40478edf266a100c784828508023bd4040814b1d42192401f81e3106e4a2c8c891c312ae4b9c9b08247268e3c8c25d82cb1e52053499a808f1dbe10048f5878703b108260478edf00b20822076c0a51c5a023c76f933508063c2414284011dea052c7508649007e06c40e2936311b902960a58ea1266a023c76f80ed001e01140278d1d1b7e0294761840108063bd4784884f11ba20fc2378fd31cad0296076804f1b7e011468e802b02963a8402f82111dea086c0928f23054a20d490782d312920292169c0ed02963a8499a808f1dbe084477a84191e1218ec0228d1d0cca0a9441a920f26a613ec9458957001e079c0f28deb0312071c73e82870d1d0a9699a808f1dbe084477a84191e1203b40228d1d00be013c6df802b03ca02240438d2d050e064c0cb8e7d24f637aa10dd335011e3b7c1088ef508323c2433280ed008a347402f804f1b7e00ac00781e703ca234c46e920f107e4d4c27d80870326065c0c48dea842303b40228d1d00be013c6df802b0362021c0769335008a0f940a58531084e3a840278dbf098e34740d8805f005620dc8c8812504363c8a076c21123ba4cd40768f09011e3b7c20c8ef508063b0c20e8d1d00be08446df81b102963a84263821b8f06386401a4211811e3b7c99a80ed1e12107468e84031d86052c75084191dea193c1b483771e464b9c469920f12e23ca410882510f220bfa108d335011e3b7c20c8ef508063b0c20e8d1d02963a8479192e711a6483c4b88f2911ba20fc46c91ad098a161c2bc84ef00be00cc8fd93511cfa064c9a0853d1cae140410840ed846e052c7509335011e3b7c0f385810af2161c0f480ed1a3a106c2028ef51d86086c79184ef098a0a949a88095037a00a46f59321151d0a960478edf266a03b468e841b1dea086c0a58ea1080a3b0c332863b046e079c1b4837703d207946df803d038a234c90782071bd601bc014861f04a20bfc0e1834d030d086e99a808f1dbe03b468e84051d86199420d8ef502963a8431d91f71cfa47746df88e10dd209f427f85011cae3ca4108d35b1bd503b60a58ea10c761a1c11b9335011e3b7c0f381e303d200cc0768ec3076e100408c80291dea34b402b807d042237ac6df81a5011620dc8c8936125ce12ec17c8f2281db052c0408687266a0f9421380ed1a5a0a1c73e93691b7e086c78e84871b5d08a632c91808437052c7508ae50cfe01ec13689b71bd60c1c01a8101032e4aa2076c66502963a8431d80ed2172023c76f820981e6361a076c08f1dbe354410480ed1b0d08260a58ea1011e33740ee805f0066022441b8835090a12048c8920f210a4d4a0a5c08f1dbe052c07c8d508297023c76f933507f23b0c2088d1d00be103c7848665081a3bd40f385810af2161c0f4814b1c5a472c029865b041236fc10d8d2d050e01dc03d8e7d1b0e37ac29391810a022e1c79184f309922a2a10dc08f1dbe4cd42088d1d081a3bd41048dbf0362052c716865b00a607a40f391cb005a0fe4761805f081e3c2433281e5011620d494588a7241e255c9a98207265213ec6f58f2300f6395c49383072302076c0c54209829638b4029808f1dbe4cd42088d1d005a0fe4761805f081e3c240f381e304360824045928b12ae4ca479184ed05f1082632d8053011e3b7c99a84111a3a103c78482870412094210dc053011e3b7c99a84111a3a103477a81e703c6064c0dd814904130bc473e414b811e3b7c99a84111a3a00b41048dbf00a2023c76f93350822347401682091b7e103c78482850c7a0fe476181e302963c8c994895121564a448e18deb0326086c123414b841236fc0478edf266a104468e840f1e120a1431e83f91d86079c0f184ed0296064c9484209811e3b7c99a84111a3a103c78482850c7a0fe4761840d1dea06c494840b781f63472052c7851e51023e2058d871cca02940478d51009a02dc1ff80731a89057e79187831e5102de05283b5011e354402680b70232395c68e84070816361c02c815f1c5a00c466e81dd01122c141528e491e3904660f381e9047201fc01440a58816361c732815f1c5a3a84324803f075a12442bc858b08ca102c6c3822f011e354466e81dd03c607a407a8d1d00b2101c044887b106e20e48c891c310ea034c80f9361048e0124220843b070636fc26182d3023e048408c91f3014a2b2414f8209112208a42f18906880f057c7168277050a0a0472b8f09080e39f243dc649007e21ec90540b79d8602dc205c08f01d635420afc08f1aa21244025858b03c615e40f480d30182119205bc4791b0d023e2058d87011e208c72b408f93a2347402e8255011e00b42058d87016e09ec6968e7d23f636fc0af807900ea3b0c6f58197010e20d490789490f223ca20afc08f23f636fc32789d11a3a00b40f381e923963a840d48087106e464409293251e4502de047823713a234742058d870922162c2bc80b308d6079c0f181e9016e472c750844513fa)) (q (ReplayFast.packedGroup 6 0x2a3e2158aab08412a2e056823a94370f342ad84f49003176c1d4880093cb1de431948198b6220624f1c0d522a92746367826490930e3c42449cb8b0611923bac14109e91c6e38d89468ed71dac3ba863293930e3c8a849918cce27224bec1e3263125ee02e934090ef192443b40c980220322230c5bd08c125b633089688c8f18e49a3415f8c8e057a4aec38720e5252625791489287124c93e4933871e46c2464c285237d041602e9070806f00dc08241c5807a071245ec3b3119112b61d984ac91131ef449946a38f7a1a8a388c5cf0e211ba61ce86e888230e44208487b807e407a14ac06b052921d632c932490ab166c9264125807a0492428c06f117921361c59292909316c484b433980a20ce2176c0691291082e176820a8337195c0cd40c180a6030241cc5b71285209e20b8990904701fc4bd425380a6094a40cd15103fe029c8ce471187461fba374c5c71fd1189e3b587752645178e2e983a70fc5162e06782128b0f1dc419a451d901a0992276cd4b1a921632242c10907521032237c38f03f91186299916e88af176c1d487e2883b10bc2cc856e883305cc1d2833088231d043ed440da2aa0422205c76f0f591016028925724510f162da81fe86ef1db497c43578752176c13287e30dba4be218ec3a910910c6e22b84610b190be6328934e85a700cc31d92910cca18ec92f803312a2253c8c8920f26c214d49a942a5863a0d5c18d422b9112086210dc0310c7a4a42105c10d0e21082602e895c83d318ec3b292e683bb46448e18aa2833701441e24197882e4bb2051c27d0145059e037810b037a06320afc2db048d0576966826282970c2c12e412988f2362a093c03f0c92482a08cc01f2465029605281af251a21f2080c221154903b60d891b6814b19247d3408f80964b12015c08f0dea00aa030c04f258900ae047819b014a079c0f280ed023208fc32a92c5009e012c992800f0056014c12682cb00c204046828d191a2a33bc692863b038a131c46c8851235a25ac093923519e61c146948327030e06440c991c0820304040a58db91a9a3c440948e9c829709fc69c8d9f1cbe3904094d2e70362131c09441019de209fc7274061811e046432a824d059603b4992819b258a014c02784f50056003c025823f014a16041b885870296208c28e8ae5100214a4030815f020236046b18d8f1ae60574973415f9bce37646cb8de31bea37c431d9205098e1c14998410180b2040474c8db51df6065c974935c820304042818f151d56372c31d920502bb460c093410183ba078c0f28101046608d450d89cb13c62a641c4820b0f724ad2080c15d1b9604046ad415d80b213d40f2815f1b72371c6d28d330cc64b9c2628065075a028446e8ba902ba20a20afc1011aae34fc973870507f104060d28059014225f4753822b23ce021a030c5810b0e14a40158d051a2a33bc6738cf319d634a41d68127098e040405080610a0621345458818823303b40cd80a5041204644118ceb02be34540a58cf30a3a34a428185810b0e14a411c81e703d2079410281a1157627940e98029069e01448ae810882bf02941048119104601fc37d84048233066c07680a50412052c10d811902be01fc75e807705f2121c3728e3082bf066c07680a50412052c10d81191c4e00c477881a500b616042c3851d1e2a14a40b3920f12e2465c75e414b83ce16042c381e500f64d6c191933f0a4a064208cc19b050a029410480ed029604640078ae51c62057c9c18e1282bf11dc243800301e6359a08cc05b03360a1471080a5041203b40a5815f1b3606c401783b50b1616042bc8587023207bc3328855040d057e32983b51c4208e42c581e70b0215e42c381e900a2046401481ef00f619946e981a50a02081c47191ad12da48a41f1845d0851052e10485810b0e052c03f8685267e14749a4414b83ca109c08440ed814a057c0a580ed05a5052e67f814b1a31057e05292c50df6057c0078ae510460a920cdc0a506d20ddc0cd840b0caa4b14027824d05fe1e6c0af88230819057e0af8d1919f609f467f440d8df6102c962800f0336029457286f5054b0a94208840d1ce20a1c76d44119d020a1c786440d88fa360c1438d6e8817066c052840b19fe052c37a8d188817066c20586f505a5102e05286f501d910166878d0b08f233aa0cdc6fb014a078c0f48405001e4b1437a819b04124cd4069846300fe1092202c405258a012c0cd44058f4e1012203c0e701f9101637d80a504124bd47f28627014a082441180fd266a013421242a59a1e33ac23e8d2084130a941048d1888071e7c3d287dc87f3209c91a42f99b060a146b3421b9bce0a146e9415f82be086a169ce79050a381a076c28701d90a961528e5304ee389a152c27f050a380210dce7904fe38f2104ccfb04f233da0afc28704f6394a0a5c283050e33da076cd190502389a052c1e50212082405b80a502be03b437a814a82bf0a940388209016e057c2c0857901f6086a0afc885104601c40af841b083e15240058d7905063b6a104c0a503ca08244428e8102120a9473686fb08ee39c2152c3b70132046210dc5fb02bd082605280b701da1bd473c415f83c64dcc0af9377138d057e0f289dc8297389c13a8e5281db03b4141827d1c0103b670382791c7902de02292c4814b03d40cd408f811e3b7c05b814b1d42) (q (ReplayFast.packedGroup 6 0x3dc686082771ef93d9683a906504f63d927b1cf8d1ec609e41428f709ec73d8c13f90629f1b427c7c6827721b54b262ca859319314aae1c781e319bb45d466e837e878b033c1e252a9844626b2949c6bb1d4d46261cc9188a51b16542c9859119914a062de850e9533006454c432d8d760e2c196527d8036003c0a84f298b92058410647358e6a3ca284bc5af212d49b61b187e2a4c3224c14e524d851e0ab2921c0c1255a49069338468a46b002c07e5233a5b60a72915c5af0e721f728cdc719233546d615a91b095e3499c5b681f8957b2af457849498b622522052c03301493fde843846697570b241bf4abd97562af27f6c021058a46d279acf3517c1054e1d481e30f820e4c8ba81529eef04dc0fc432b8752371c282818c85930cac16441c383860862389d1710e261632713ce27050e3dda776cfd71fee0a14713473d9fda3f5c13c8ff6845308a432c93588e2b1cf43ed42c982221c541644337873a1d6c7769241231109a613483369fa30e147e8522984822f827e8c59d1fa1485e5618e1d00f60742593c1df03c22c9a905c5af09dd481625488ca9fd319443a740d18b6a04dc0684fe182c23f82305c1df1fd2182c0f951f38e321d828f3c39d1dd9472e79692ad0fb54706059917c81a303440fd51bf8d02485a8dbc95d193d46ce08f8a4aa2df18648b7501f8fe61d4480f51b1851e0e0c41042e98c4a0ba28cdc11705c1465e1a082e0a307445c98b814e80ab0f6402a51498ede45228c0c34106314276392859b023e4272776c5c71dd945be30d86dea2bb154c3bb87b0a08716bc821501f86b60acc80f515382b63f828a4c545255d42e63648760a16b4b2446346cb8b661b2a7a3c73f1e8d1b2e36590ab8e7a1d8284dc6770c6541a639f9068a13312a426850978e7e1d82848c36322a939961d28e648c170b54167860b05353fa61c18fe8a10b22b44635073901a371a838c2b518e541a62ae87b29fd32174431881d112e3fa280fc33304aa0ab27f4c35b059a0a6a7f0c39d0eb6490c3744e07a51e05cc70384189fab0b1c39a86429fa71ddc0bd932d1fca39027d3c6b108d1341624b8d049eef0a047f04f738dd609927b6c5a302424a027aec4af24dd3d1e2ae87ac9e8b0a1487e4f4390c222b416e4f3598e60cfc62c4f298e8618ca791c04b16591cc61dd83b509dd1cb61c890688c0f1cc4303872c9e3b18f41234f1985fe013c17e4f158ac610aa788cef5008a0bea75ec1391d7a4b1a786cc7315fa0d0c5f04f0984fa3dda781cd270f92347a77dc4791ff52eae0ad81571755150e2a184af079a466a3e8d2610fa13bd617d8eb1049d3bc693082a09acf158c6b34eed8eb61fca771c4af0a8616b41e684ee830306040be80289dbf16b473e4edb87221d049b840ad815a46ca0a9c5b703c644f40a986a504c93b563a0880910713b3e25b858c9d8f045c5254daf874a36ba761c75b0dd214d4254815b24893af675891ff05f5358e38c8d629d6b0e9c9554eb185f6196417f4eab885e4b0a753c38b053e3a8693087d69d3b0bf432a8cee9d33172c9774e93919e114212fc26104be49726a2cd4505353a06147829a9cfb15148a94d45822e351273cc5c511ea2454246856b0a2539c62b1869d0f6539b63678d2c9ccb17640c2821c990b0e641d08c849c0f381c19a4baf873e0e845d74e5f9eda3d741418f729cb71b743fd4d738db635ca72bc5850aee13c2729c27309a523ee2e588fa82a71efc22b82650bb619ec0a94e4f823a292a724c019158533ce25a87690e6e33ca720c5530a5538f615f83309c63086403a91549c5b26044c786e89b2f365c7bb4e279e863d141418f469c433a2c78d82831c75384e7458f1b050e34ba703c6831c0301dc97a44b9897216326fac8b310b937c62a98d9a9bd7431c7bb828120d9379e15f87710665378e037818c9bb322dc1524dd3a3ca4b843fd4dcb80e246826e3c77108ad36fe26290ee9b7314d48b74db5913a22cc15687e7062d36be3bb8185066936963aa8759128a42626cfc00f1585366e970932f158601ec2954d979ed609e47ca4d8f82b61d6c152494d8bb60ea44a64d8b8582042c17d4d878e823eba6c1c3910e8210443628cee9b030e446bcc8130fc135ce36190269adf1d1c0a083009acf1a74214435784ca1b6c1ab4153a2e2054a6b1c23f05f9356e36787511001355e2e590b49aa3071c10c4d4d82f20fb42954d4b931221326a4c56303ad351611f83009a7f08f466e4d398ae248aa673c69d19cd035e0b880d6956b0ea406a8ab49a671d141804d2d901a49a2694c16b23c534962a384af24d9348611f82fa9a3b225c4314d198e321f4a68ac0b308d5343e03d92f49a17176c8b14ba98262050c0144189874e0afc34e880d19d649a43b88ba90f6209ac36d86dd08ae0ccc19a8563023248bc01381889a0b0f342344cff8952107258dc4cd212125364a6807715692af658d8161157933ee1ba836705f932060968028972f08648b9818c95e32bc46408159172d33de2cd87d699e70b0c14943f987f20492677c2fd05fe013c1274ceb85861cdc8f74ce78ac61eba66ec2c100512ea63a287aa971315643d949cb8b5a0f344e584ee93cb1dec4f24a8f951e003c023919908512e1e219843504752c86025897495570ed41db8420954701341f14a9980420632389c7130c65) (ReplayFast.packedGroup 6 0x36fa133c2310e0a0c4c30b88df04cd207e11b864f213519be73d837306f237a40d192911caa0cc413d830b1b7e3c5c337881f04f61efc5eb8ac512ca15741658bd1165a1c947894dbf8f861f043408dbea5234cbc9958822a4eb016c0d191a6a49345fc09251d19cf639ac7428b1b1b4546ee21591a8a35700cc0204aa38f8a1f0c1db8aa2a31f258438d86bca20f32a436c8c40a20b146c19751038d6600144a3510192fe43e68bf8e92865f1f0c3e08683065e1dfa87ace9b0f0a3ab2173c04f05cd43c658192e6a1df14648d54e938c764852505c7c50f82282a218c4311d26222284dc7c50f860edc84d508b836a4a42302c60512ae4a2c9af506f836a469a81cc1af234d3fee3e2858906fa15fc2bb8ead1d223ee61db91be9e473cc48e88dc49df71c043d94e89a59a4b92708c02d011137de01686372665207e007804f1b7a207c93a4deb80ba259a480c05d076e1f143e187c1046e240431986350cb238446fb877f0a2e37aa6fbc14b1bed37ae333805d02961a3c6ed8df31bca37ac4a84e118f861f046f48f171d3e3c4c0d1877f0066022c28b88371de637ae8c892e69b7f145c3bf4bc79ee22bf410fcba1043e2d9a5c0ce4b00d63ada505c67d0dbd24a62048e10924b06f492449218cf61b7a480c7c50f8608dc1da865b0c6520ee31f84c508860f0a413c63b0c723aa23c4c4430c822e0424a453d85e2499a0aec66702b914ee10c81088a3f00cc320936089bb012c12786191a1d11661798f2288ab01bc02192de882f0a641548a0a881f37ac13d82751ed50fbe2648bc68637033c2344087890e44da029c4550f221e0c3c491070f1e43e434d80531f02105c6df808720aa01bc4138439082e011c04f849f032643d42f58541092a240449240878f121e4422a80531f02065c878869b0f1e43e43c19107082e36fc4138047010e01b47fd849f08f243d2043c09f03263e7c338918f218d014e3c787890f2243e44949055034a016c18d8fb9005a021c3c787890f2243e4494905500a643c428081a508aa1e0c883869b106a20ec90791ad2462081c29e90c70cd236fc882840f21ea0a9c77d431b8f121e4402990f108aa422c87a8efb0f121e4422a878f21f224a482a805321e214043c191070d361a746df89231242483c9188207218e19a4153910480a71e243c8853b0f121e3c33a87830f221a6c22a892907fa020487c9055034a014c837849120724c7c7448e8b063611641f792568637115434d83fd0f121e3c3c18791010224a487c9055034a014c98f867520de40e426e85ad1d123a2c877831b07df147c1f750ef8d3619d42359101237610cc3b48118a073020487c9055034a014c98f85ad1cfa0fba029d10700a2014c18081d7207241ec16d8ae89b7f12ec264931f00a240e2494c4550f221e2449490f107fa0fc2494c4550f221e0c3c491070f1e43e434d89290976132481c80510d3a4c7a494c7890f22017c22a878f21f243bc494883f036e36fc7dc908b21ea11e40758ffaa1df1e3c3c4879121f206dc2a085eb0a75357e0188d5e9b7f00b40434923834a140429e44558f121e44877878f21f21e0c88384551f024b9c46e883f0066248c82a81a500b6021a491c7890f221bfc87a878f08aa248c8f5842292470fc449144558f121e0c3c8878f21f236fc877910708aa14ee37f90f488ab14ec27d8455124743c423b86eb220914ee49185eb0a75248e322892323220f0c90c8443088a00fc8818fb9011e41ea918c67124614d769ae8f90a50f169c9434dbf9b7e441a9b9c3f110460cc27b7c2751edd3da67b587c91ed14dc62f48002a6d34da47b38f7f04ea3dd29b4d369050209ec8335369a0ee09dc861536390461ddc997535da14e0a0487c5153856a454a9acc6c926a14d561208002a6a3204c84b53398d321082939c8550e4a49ca776c3a30419389e7138eec9bcf0d346f34189869a062210dc28504353ca601893388193078c0644d5787363ca2694c12f1a51057e1d08d56807700ec0af408584fe0212440c06b1101448e1cc9122a0230e74808472f80ea1cba96ac07d25a94d2e1ce8c3887eb14641fa5349844627729a0c2fd210e0bea7c6d34b1f1a10aa99bd285167112ce1c484b29adf0d446b753358032003c0694aa7825a2a9a5d6c5c10b8616f45d653318cae0f8a1fac07d07e92a8e342863288c7118c5515325a6b61492990c61907e94c6609c81da8e9316dc3a453078ab610a297cc56308510f3e21283b5079e18ca259c38d185104d62598134a5df164c2c88c92a5db19543664aa7896e2a9a40dd28516990f6e0b283db1036195c18050c18c96193c17e43dda1820f72974c5950b22328296dd2db15f214dc64e52db8a7214cc57d4cd5a5b62c5c29b8cd4a5b714e42998b1ca1b7165c2c9859116ed43061c78143009a07e2315c61d0c550b061c78d3f05fe0bf411b8ba884571a0c9ad822a819b03340144135858204d284fc39f17752a9e1608aa6a0eb186499b5065994e4a146124b7d8b2a165c2c98b7ca0c7276411089c2832304b40c84f7d9efa2e127c6d37d07c532060248c8096f72dec5b04f7d84422caa7b8c101156608945914101844604027b2c65307b52a8e3298aa29ebf112c6164e5f9eca3dc47af8279050a397a7b8cf65050e09f472f4f5f9ebe09fc82e4f659eca3dc413a82811cbd)))) (q (q (ReplayFast.packedGroup 6 0x17b464f40f7808a0dac2bb81bd240203dc0ff41c78e021ea20d3c1a71f3d00be0e382e7099600bc73b8eff08360a1c13e8d172346394220dc4a317b100be3f58729083600bc26586390cca0b9c37f86051c261bec84587c90d1225444b09191246e2464683812519e2013c50386bd0c261cac165824a940f112c07c8ce89233132c17382871cd637dc07c8d3c8c0b0b9c01784cb0c72199434789572516246402f860525ca39aa48cc7290abe1fac20d87bf0f821f3469747eb8e52106c01784cb0c720b9c0e387b50f16338c7568e87123234ac4bf8951129e255c8c8920f25161faa394c4cb05ce071c3948bd90f162466743828701f634aa394c02f09961c6417381c70dfe1ca43d58bd90afe0dcc143827d0a76441496f8cfc8e530dcc2bf8e870a76441496f8e3f1a0209fc5ec44cb805e0b9c0e386ff0f7e3bcc73d8f170f163c6c9bb8d1b0e52441472a827b1232132c5f749199de64ddc68d8f170f163c6c73d87bf0ac61bec78587c9036a2b4a394cef326ee346c3c58f1b1cf61efc6f481a3124a158c37d8f0b0f922bfa017c1c70dfe00bc7798f130f0a3c5a017c1c7005e18ec87a8826805f0b9c0e387b50afe0dcc5858951129e255c8c8920f2516302c0178e8519c23aa439487eb19b2349a3f5c6650066485493a9353242212a42e2842f0b322462017c2e7038e08dc32c91dd0fd6281c7568e6b1b4e379420d8d0700be00bc744c1af0115379645387c50f861f044fc8bf10c661a0c33d8e431d4a1b6414a4a07a3ba15fc1b987851d0e37345038cd91a55302e74d8efd0cb247746db803d24221bde2c4857f0aee161437d86f6961719943444a0780be40e23f5c2e7038e1fac3c28e868fd70a1c07d87851a551ca6143850981f6349a173c1c70a121e7c17387931e710b9e284879f038e1bfc3948f171d5a199441393771a561a244a89191024a48546e684bb039a0b9c25189248e531e4c284c1c70dfe3bcc77f86650f0e3bf474d8ef30a1236dc376c2f116d917de5f78be90e4a2f0a284c63b1d11071e25181c689bb3c6c265c7c909871bec78541c789ba19b437f85770b0a1fac3cf84c31d3e3aa441386890e0a25444a79237241e0bb46ed92df1a0e4d4c0e384bb09ee1ca483086551d461f243d28eb2838f13ec0e38de489871e7c336892525be071c376863b140e12ec1738e931a4e372401984cb09861a244a8894f2322483c9038ce10cda12443da857f06e61f049a984fb0a1210bc2b288cb0bee23dc79f840d035203546058b0a9d2712ec31d866d099a1a244a7920f19e24d4c27d8de498171f9c2464a078dda18ec49281c725be1e7c33683af0aee1614503906109ee302c6938cf11d131d940924c0ba42a37949ab88d2940f18ec30c86550ffa281c6938f251cc248548bf8990940f18ec382868912a2464491b8e9326c20f0c39491031a3d1bb637f8925038e4b7c3cf866d075e15dc2c28f131a3619143828a0711a62364907896b26a613ec6058de509ee418430c86550ffa3c2c72a8231128a1a8478786ed1e361f243944de5894a1592605c4bb099a0b9c6de4a078c8a049490a8dbd09760b9a492c57f06e614ea3f5c66d0dfe3bcc74d863b0fd6379495f82ec8fd73a6c37f8ef309ba249468b80330c76281c3f592110df61bc48c88ef71df228264a8896c940f15fc1f287510b0a149433687c124062fc45f5894f0eb6229c4938bcd064639423f5c5890afe15dc2c2827f1ca21ff437d86190def3bdc8ff8e8889bb1d4437f84dd0e021ec226ec4dd0ded1f365038be488ff11fc48346f78dfe1bc478786ff090e03cc6c244dd8fd619b431d86f70f9a1a244a8894f2322483c1768dd725be3404019827f0df6481c71f8e7f0896137469e47cd850e4ddc3788d23090e03cc67646f78cda480c4a78957241e4a2c17686f71bae4b7c9958d0089432fc42508c0a8def1f0437b84a317e11bde3369203129e483c176863b26ee28243f386f70f9e34ba37bc66d2406253c90782ed14121fa43f3937709220ebc37b85f726be1f329bbc57f06e6336620d92df0a751f3690189510c761ed43df87c119b2347c3e687971a4d4d7e336920312ae4a2c995c05f25cb00cc0444a098c76282497286ed1bde4b7c3e78d22a5cb1bc479b4a0997b21efc2508a0797c220145f147eb8ea21bfc74d87011d661fac3f38a038de23a923f5ce9f1cd6280c3f587ab23ba369a501c28701f6341a3f5c7c117e2106c2b18d07035e2b523e6c6a10e0a251c11982351412280c50387eb0f99259e0358966924b011474d863b0cda15dc2c291f709de3bf43448951129e4644907812505da36dc6f282f112494b7e022841b251141860279060a11739fc1438d1e8f9f0a1c019908a8f9b1f343e7937f0be14b3613d92e49d13112c2764d8d9d663c1c9738f3e8d331a643194bd78b1215dc233808f08c92f466bd847d1d912cb623b8d8c96131bfc760432981823a5474d8b091d522cb4721932f00fe208c18388db09f6145c7528ead0cc20ca2596c66700ba1a2c4a788a7268a0c1c3ff8dbf1bb60c4c7564b09876e0f943e287c3046e19643cf8aa30c663fec7358e430cbe3a22562c6fb1a3d25963808d2e84cf196432a86190c760eb41b98379060a2c2402b807d00fe01cc67a8cfd1a2e347c6938ced0cce1bc469186a10552099c69587930662) (ReplayFast.packedGroup 6 0x16242bf85770b0a1994470936f1dee023c27640f780c2045c0768e57005e0f9407b868708422fa426384cd1df903de030811701da395c0178bd707ca06c449184cd17d227fc211842105ce1282076c061005e2f5c07680f7034e06c449184cd17d227fc17384751e150b9e3e287c3046e023c32a86991a9d06c608b836b0aee02cc222820117e62cbc2668121023a3c4c5e28acb06a206c20d3c061005e2f5c07b936f12fe492449140f78cb21e6c07b936f034e47fc6a941a78f8a1efc36640f78f8a1efc3668f0a81db00bc5eb86ed092615642aa8bec80c300bc5eb85770b0a03b48ee80f709de01840d384450dd9069e03080ed23ba16142bb80f709de00bc5eb882723ba248c48c84bb034e156417341a7834e347c8808f0a834f023c67481a71a9d248e792808f1ab1246623a882788861bb2030c0ed23ba00bc2c2857701ee13bc5eb80611dc2209c6a385f781ea17da413c44b0ddb15645f341a7a1f24ca207bc0ed009e00bc5eb83e501ee069c3768d47104e10945f3844b258a3b82413d1dd1dce013c3e287c3046e193c9628ee1089619143f5c9fd0d311bb6017808f0bee3b82322c7bf17d22fbc26287c91db21e8477745f7805e2f5c1f287bf23fe193c212851597de2f9c284c6bb1765069e07b802f034e03d46a341a781ee00bc5eb80ed00c23b848ee8ee70c8a112c0d98be72322069c4a8841f12fe3b720e4c36b0aee0bc40e4814d01ea07fa26ec69d084106ce01c933281ef03b407b8443088a11d40d944a18c9e1f143e182371e4a1284319867308ee3c7a250c9f913fe107c2628ef688eb193c8ff8d530dc211dc6aa41b3888a110c37681b317d20efc1e082e708ea353c674805f212a25fa23ac08f1cfe3c2c3e78d1e85cf15fc1b984550a7506ce22184450dda4774027802f07ca108421281cb16da06cc90084751a7a35646a78d370c8a01a40a5847705ce34ec1538d5488eb023c074841b88f23622173c4791a6106ce8ee804f05ce187c12740f781da00bc5eb8bf30dda03b40d3802f17ae27f43df8bf917ce477402783e50f8a1f0c11b81b30e4a2f142af856317ee2b2c1128b2f083603dc212441b93fa0b9e1b5857701260b0406281fe836703b40d3802f17ae1efc5fc859b17ce47741f287b519c206c42128f130396199456581b31e4a023c4608d58836718ec332868d12a2253c8c8920f0082000423a847107d612a45b98a4a83633a144fe87c50f860dcc1bc82370c9e18cc33c86750666398479c830d179d069e0178bd713fa2f9c1f287c50f8608dc21080f78c9e1a62076c02f17ae0f946d980f717ce069c0768bf3036236dc21184c523ee37220d8c7bf17ce1f043d2855f0f9a37420d3c02f1b6615dc2c284f71cae19640d840f7888611146e0808f1a6903b60178bd71b6603dc0768db7034e06c63cd8dbd26de47fc69a41a7805e36cc1f287c50f860dac3df8379046e372417f85f704a2005c0228633084a11dc3398dc481ef0dac2bb87bf06f2161432a86591d6237046e484f708862fcc5fc8725178903b601783e506d61efc1bc82370a62395c07686590c9e3ac46e484210bed03b629883e50f8a1f0c2bf858501da14946e684ff14022fac078d3390c6503b62988db30f8a1f0c23b8dc50cf618cc4fc869d155500be3e0802f0a6203b40d3866501ee477472b80f10c76480c470894f114e483c1038d99036237349ad8da100d609741319231060e13ec28a8dc50db212842998c02836314c41f2857f0b0a1d4427f852509462faa078c0f70cb200bc8ee82370dfe03b46d381b1094615fc1b980f1081906c629883e5084e341c02f934d106a483c6f289711d5903de0d3866501da00bc29886ff07ca1f0c2bb87bf0f82161411b84ef104e06cc754868f129e255490791cd040e376c0d884c91b4e03dc2138d070bee25c49a982cb05e23ab427d85351cd637941a386191ec106c629885850aee13bc0d841b3805e14c42c2857709de069c07686ff07ca0b4c0d884c50a11069e076802f0a621bfc1f285770b0a3a7c0d384ef1e2613140d8cbe901f6109a0d3c6ff005e14c43e187bf0cb2477472b874f05960bcc0d940ed805e14c437f83e50f861efc07d8427034e3a7c68d805f05ce19648ee8e571b7a1d3c07681b1098e0bcc0eb8e191cf63c5c13d935b1ca90b9e37f81a71d3e03ec68d8033005e14c41f284270aee1efc2c284ef1e2613149738cbf11a6236446e920f235a20fc4b889231e2e37a49ad8e5512f639ec3c684dc834f199407d802f034e341c13f8e430de21bec7528ea312da253c9078971040e3ab49ad8dda834f069c33286ff005e14c41f280fb084e1f0c3df82e7083619648ee872985e6395c3a7441b8df600bc33280fb08363c940f48d1e883703ec01785310b0a15dc27786ff07ca109c3df86f10836349c2628cbf0c0b3c0c4b2441b88363cc44b68951232237dc24384cb9ab203ac6c8441b8cca07a2173cd010df6422c17381e91d090b9e29885890aee19648ee91ff1cae368c23682e71a79069e33286ff005e14c41f280fb084e16242bb828704fa341c67e8ac50df6069c32c91dd23fe395c678846d19d20b9e263844b1961069e683833d0a62349c26281a719ea4d6c3d741b38a62395c74f8dbd1cf6131c0038f170f020b9a003c1b309fe001c70c42e78a6215fc2bb8f1b0bfa)) (q (ReplayFast.packedGroup 6 0x33a48ff92670cb2099c1658d27098a181430341c788b203ec33080650c6e12844a8894f2322229c078843d038e341c69381b3024a33a429e8cf0838f03c48c880650c6e071c0828e431cc206cc0928d3b0a7a36820e3c065232203c431b84c309da08c413f81c7041113b67218d6d036603ac69d44c38c6e130a078c7c30f7e19648ee80f089873aa46c881b301d635620e3d1910cc21a843df87c10e32071c3c9878d1b1a1f2436c8c0c838f1c648c886370d0e130c382894713ee10040e344c39d5a364c0d980eb1ab912864b4806488b303ec33080650c6e00bc7488d0d09421d940d98d4308b2499c76582f1024a36aa250c6610c6e39bc143920312a2255c8c8928b0366350c0758d7b00b241ba224d191141110f62bf85850d0a4cbc03f933f064a46a48cc84010a51099e68b840104cd106e5518da080cb00bc03286fb1d89019640f84c30de20dcc1bc86fb1d463c7c33080fb1a3e00cc032841b080210f401a87930a2e4dcc6df443d8f822fc43f387011e5d106e7518ef704523c948ee88e11b8108a6841921880cb1bec07d8d1f00661f143e18237211609fc72c8685265e1ff41148307064a37b479280350836100477b850300c9106e34287fd12490b9e93a8dec81e31e7c39440619d2a00bc75b881f1dba18ec5eb836b06f208dc0308d4703323b840d9919112a203c4773865923ba21d47968aa31e22392c4c88d1081e33a5431d81b32322254422583ad0e32106c739896d1dca10f422482e701e11126143827d1a222214725443d8f7e2fe465b8449050e1024688441b9d2a18ec22581b32322254421e84490f26106a224c7191d2a15dc3df85851db213bc2628cc8887b3a5431d81b3232225443e48eef0f1a106e77483f98cc61a22030c02f1d6e207c76e8e950096499c12782cb0cb23b9c1fc82f100c236ca1fcc02f1d6e207c76e804b049e1964773808f1dc23a5431d83ad19b62f5c3da87bf0f8239cc27680f10a620b9c5f78c0d17f210242af85630ab210f4224854f1a2230245698c01180e17040d184c126861442173c7c91dde0b9c3c58ee885cf191c3828663129e03de07b8bb513d61acc4a240f78d6a1aec4fd894481e33b9c74a85770f7e161476c84ef098a2fcc5db86bb1801018631d812507f246443068d64805f00bc03080f101ee0b9c76e86650c76106c77384a11a8e499c27682f1108636ca276ce73050e03d468844a1805e2f5c07880f705ce3b740cc8ee10cca18ec3b281b2883719641278875008a39cc1438d1085cf00bc5eb81990c9e03dc078802f07ca1f143e182371dc21bac77286690d420b9c31986750cf23ba47258b8108362c846a34475890e35fa20dc2310c820ebc0d988d3241e251496b87051db21e6c77342e7802e25d207bc0f70dd603c41738443088a00bc5eb81991aa603ac20d42e785ce03dc03087c50f820d1c23a8479094203ac69d827f01de33a2250cd6d1a6209fc07a8cec88eb353c07584791b090b9e07b80f100c200bc5eb83e50f8a1efc3e0847905ce1bbc1a384751e163c6c6c28e550c8206cc03588d3241e1b7c33d8f1725ae3bcc250879f01de3c4c21287c9196d128672a8e7b04f603bc68d4475834e03c21a3c67f0dbd0b9e01781b197ae066207bc02f17ae1f143df847701ee4bb478f41a78cca2162094c69d14f103de23b80f10c82110c07b8d23006648448c88951025200cc37e8f370bde1e22094cf0f0cca25a207bc4770b1215fc2bb858501de04a2078c02f1d2a03c407b86eb1d3d06663e287bf25d903de0178e9500c211dc23c8ea51aee0a9c721827f01de341a076c6df1d49018603080ed1a82023c2fb8ea281db01840768da723ba3aa4027802f1d2a2f5c3df92c51d46111c5fc87c91d661bbc07840ed805e01845eb87c50f7e03b49768ea281db00bc5eb87bf0a2a01840768e9f0c6e1994017868d129e229c1f287c30f82108421280f70c3219640d38ead0332390c493854f1ec106667548e9f0c6e1a344aa91cd022e23948828dcb23a2376c18382d903320d1a0d3c06101da3a7c31b8665005e3a54346894f17ae1efc3e081b1034e390c15384791aed03de076802f07ca10940308e9f0c6e1994346894f17ae1efc3e080f71d5a069c0d888851c8506c690788a7075e08c449392310eae1d6c4a28c0d0d662fea0d3c0f11d2903de030802f1d2a1f143e1823701ee18cc33d80f081ef00bc0308e9517ae27f422391ff1a8103c623b8ea481db193c11b80f080c300bc5eb87c50f8608dc07680f70c9e018422187eb17cd018607b864f01da1904030803d022e00bc11b81a7036212ec72b93610f3e234c46e8e73241e20fc1738d11008a107c944878f1bc20bb477442e780be3a220d8c7c30f7e1d3c3cd87830f3a0b2c76c8ee91ce6131c00341a7822e1f143e185770b0a13dc7738645099a27fc34c40f781da018401e8117005e2f5c2bb858501ee196427b81a70cca06c458d8ee6836301048bf897e834f3b747898443099a2fca07bc0ed00c200f401781a723fe03da0d3c0ed005e2f5c1f28edd08862f9c272842481ef1904332868d12a2464402081b31a8d03b60178bd70f8a1efc07692ed1dc103c63e287c3036103b60308117005e0f943e287c3046e03b472b80f70cb2069c17384c717d227fc07842e78f8a1f0c77981b18d2a1a744fc8632834f) (q (ReplayFast.packedGroup 6 0xbc40f805909220184215920711ba464441f8951036218ec03280c3045a3962061c63b00ca00bc0028237154619647928647006a1e4c88282e71cfd0196002805909222f5c14381991cfe1e4c1fc803480c300bc40f800500b212445eb8be703323c2c13f92b11cb100be02c849117ae00bc03081991d8901860178e9100c23b0402c8491000a02042128bd70f8a1f0422191ab17ce464413f89511c8e0d1c4b68ec880c300bc748805900c23b1422180050066190490888d3114e193c1d687c50f8608dc5928975002e18cc33a8679038e3b347238ecb259a0bcc7374061805e207c748864f00b212445eb87c50f861f0411b808f0dc2350c3798ec9088a3b4c09486330cea1a5c65c8ecc800b0014017881f0d5a3432002c05909222f5c01780051d2234340d88ec501ea350c01c844306d615fc1b9857703fe1e24077915516f5001602c849117ae001403080650332347a032c1b100ca03d46a9406581d2072403281b10c760164061919112a201cc3448667041e39620d8c059092206c20e4c3b70f8a1f0c11b8ea31d4a195433e863281d301642488bd701d204960cc8ea281d3198402c863b0d1225448c880c309222f5c0cc8d5301d211f46c44065808a15fc1b98409251214ea030c00500b212445eb803d83323c2a002c3b700b212445eb87c50f8615dc2c2823700ca001401e8e9f1e1e110c33e86330cb23c4c0928ef309de131477984910afe15dc2fd8060824b15fc1b98124807b15fc1b9803d1d4a049411b87c30f8a0edc33e86330cb23aa431b8073008a0dec2c485770b0a3a6c27788851c86199c3448955235a0724735827d12b6376c133810b01ea48ec01442679cd60dac1bc8da71d620b641f741c980b207246d385eb099206b42a0403d808a0dcc1bc803d265e099c039840907c2027c94481cf0669099e01e8073041f08dc5518659265e1a148cc86110afe161499f9380807b0164221804509222f5c01e8e5d041e3be407a8d55007217ac3c4420f80e610245f3809f04fa073c741403d80b2110c31b83b709222f5c3e287c30afe0dcc11b867d0c66196401e80f7024b1024107840c81ef39842bb87bf0b0a13bc72884c519921bbc3e48e68807b08dc3e187c5076e19f4319865900b212445eb8667007a0cf413e8be70812492a01ec2370f861f141db867d0c66196401e8765240d00f601e803901ee1d941e184bb024a131417541259cee07246db40f780e6102484980f51a69001603283b700b212445eb87c50f8608dc68d8d231a0e18dc33e83ad088618cc32c8d2704e233a4133896912a2253c8c8923712de010441d81250786001468b8cf1231e184c1948cfd24ce0b2c178872b1a0209f407b43298cfa4cbc03f8307233213ec28b87631a55099e1338d1a84e318dc061919112a21a24133c66719fa07a603f8ae480cb01640328d1b1a0e19840f48ce904ce030a0f4c05901d611f4676406580b2139430c83f300ca03bc23e8d7680cb139432c80650cc2102421e805903d209c48c880c305d703d46ac4271889220ea0f4c0590886198431b8efd03d20f0c133d191087907a622183ad0cc218dc350896d12a246448c7800500810196022824f00e6186432c82711e26016474f84430d9e1ac42488bd70aee161477984ef0e06131440b80618bd6331a02cc02f00c2016403281e901f6346a0f4c81f01f63432032c05900c200bc0328b08838f197c33986750cf23b247668e470d421c14118894480cb016440f81e900ca39ec13d8fe51ca901960308065103e01640e38f0f0d423a7c32080f11e26099c77992e7098a235c46c896312d61c0478d87c90d7a181c22582cb24ce353a133c57f06e610043ff853a83d3016440f8e9f00c201943df81e901e23c4c133840117de1f243d28f1a84cf3c4c74f85770f7e161477984ef098a30043e487011e3507a60198641103e39ec7f28e5500ba07a4779897b05d620dc78991910cb247740d981c523fe3e920f4c81f06e61f041bc84010cde2fc428c83f117d64b5478b875b1799071e378806080b3018402c8a0300b201840e380fb0de2348a0e3c05900c2071c01786f11d91071e02c806100ca071c07886f11e6200cc1d686370f7e1f041338e5d0462199c13f805d132207a44a8894f1df2464445384010f26481c9a28bef17e23ccc3598da484cf4cbc18383251e66198c382868903d2253c77c896f08021d8c27d8822838f016403080650c6e071c37884010d0e0dcc1bc8e83050e099c38b9291066237bc72e8bcd061e24020e3c05900c21bc47418287076e071a133c6850d0239746f58f32838f3be43e287c3046e071c32c91dd0c66371432f88e0838f3be48788f3080b301840e3845901f6198403286370f7e099c504919109860164298840109420a1c5f7832900661424903405980ca18dc017823709da0a1c346894f12ae229c94580591d5219645518ffb259a390a02cc637006606cc90380591dfa196437b405980660a1c0dd884f12f6469c02c84cb046e19648ee841a89db39ac73b8e85109e47746d144c380c2071c26187190d0e3bea261c06100ca11640e3866101f6099c50491910d4218dc3df853108021284143832917de27cc4fb871b0a3d128603286370afe0dcc73581b31a7a03ac206443d8c6e3592133c0650c6e359468380650c6e1ac48c892370366) (ReplayFast.packedGroup 6 0x47149738f0723be0fd419a4077802e019c11c87c50f8601dc78d867900fe18ca051c62d048d01de0028e3b00de34bc74581b50435019e1838e8b000a38ec0378d2f050200c41b983791cd20ccc19883f10145015e74580051c7601bc697828100620dcc1bc8057060e019c03b8e69066201f4051ced3124e220c44391c32516386c7948f3f1e0e1e0c3168f1d1e3501de2bf837300ee103203fce8b000a38ec0378d2f05020dac1bc864b21823cfc16b8bc280cf0dcc1bc833300f60cd202bce8b000a38ec0378d2f050215fc2c2805700fe01ec7698dfd0346019c7a0852f061e14345e9406780fe3b4c69780051c761f143e1868302321a6c10d8f1a80af005c02b801d1d161f142c4837d0afe15dc73486551e82019c769807d1b7e46fc6fe869b0f66195c1858f1b01463aca033c6551e8239a474580051c7601bc69782810f8a1f04338865f110e0a540338dfd00ea365415489211e6d197e73486710caa3d0474580051c7601bc697828100621f0c3e0928b1e523c1c3c28f3f1c3621e4453829500ce37f403a851b1b2a1dfc154867b1e6d19567348e8b000a38ec0378d2f05021902316c0051c760b5c3c28f3e8c1b19ec3e187c10efe13ec1f5406f81f601ba081c951045901be74580051c7618b47108f1b0c7a01bc7a086630d1e25444a791c3114e212c6e881031cd2259c9518ed31bfa24a43d8410380e2424c32a406f802e3bbc3e287c300de39a411c80f5110a1a0c3198d610c1a3cdc329866111823aca037c0051c7618f4333868f12a2253c8e188a71096040c6e88dfd021601bc1f881bd11023b4a32aceef0afe15dc2fc8f070c9f17ac5f646458f1e3d02320c37306f21d44199920c8c5b03d437a860c8c3f001471d861f1d16388414082751a5e3184734461f800a38ec30f8d2f050a09dc78d8e690792249230fd2b300e603ec0368ed30c273bbc23c8d948c233acc79780051c7616242bb8d6108da0a647af460d9e5e3bbc0028e3b0b1215dc2358d61088e0a64616410f821e45cc1b1915086eb0e3405f9178819b0dd41b382fa818f005c06380cc8c0f005c0658fac829303140a444dd89ba181c5ff853717f9181e29c8535180913765668ad10a662b3a211d2db084511fe0099278889711fc2258fbf08863eea225c4470896443a23fd1291f8a11148894423993e329429a8afc88032dec64b41b1845e192401f925c802f06c400b43bba4fe445a1dcc90d11d90ede26987191f5d0ed62e387b9095216442f88939131e24543f787ed0a1e0d6423f41c7931e057a082c50d1e81009e3588936803f174c3fc40178c0e29ac00f840114a216fc1da8423002e163c2db83b9004e266448881050be1009e53b815f1451005e2008027002e0edc88b8d87029e15640e343b789ba10041da8423003e16fc0f2862d0c3e0edc1dd83b90d9a26c452b8a1314e24c4435d85310a6e14e45318a5d0bb21cc48b885250f023cba1dac4990769041629881048c0f47d42af8a508c0b1ac44a145f7900a4a122c3cd9704ee0a148714541850e0a0c7b5453d9f1609dc86c451f8afe0dcc2064517a2ee4a1228ac8170bfd14262cd84a9023e49ca276c0ef001513966c391828803271c11289b0877329dc4028a70876b0ee41da85b5080113769a489b0899709943c5880089871e843c78456894323bc49f44598482002a224c0b3128510f61d48504803f10f44ee83a90bb608644068027003e06c4195443d8362088c4d844278d9244f20d8c1b114a1108e2498a5688371d1c2ae87748803033c23342dda10a0b721fcc39304010fce251842287df0ea492a43e18b6a4bc21e5c39105fd0f1e15f83a70b0d0f0e04e81da86f744442258fc2865316fc179c49326210bae142887685cf1bc4132427191ea2172133c98310a908d61d38de6846747b42f8420f841e121c23b8fee841f435c23c8ff283d317f42ea810883931d3c3d941c78e7e0ed41dd920a83630edc1da869d0ac6027421341998aa649ba0b4c7810a4904a6119823510410496406832a820b0edc1da84a309b903de430890d09a103c6433841c806718ec0199211244e211a076c641036503a626683c7088a211446b83ca818716942fd40899efa2f82032c03f26c1018634187ae80b3081c6eb403d88f22cb2017cec108ee3c3a002c0c100b212440028081005e207c01e868500fe4ac48cc854f085500f601e802f103e0014040805900c23a7c72a80330c82110c118805d2422234c46e883f011209ec73d80f11e26282c78780c30cd60192061cd8508fa3c3a032ce9f0c820eb4248807914163c3c35089450e0a3c5c34087932375018601e800500b21f143e080611c86199c13f805d1322253c453934500ca111c6a091ff01d618646bb810501d90196183802f103e0014040805909222f5c3e08be717f610ac6df8ead0eb6153c5fa406180b200f4002849117ae110c8d5919112a2264403082871c7e03c44b486630cc2398c72e879301ed0186002803d00b22c0c8d5403d805e207c1db80050f8a1f0c11b81b11d463c2c019803d1e3e19f431986591e4a018472c866704fe01740b44061836200bc01e81e91e3d00f60d8802f007a3f9472c403d8362016401e8ea3088a354c017881f1e160014019827f160a03ac6c4403d80b212445eb8125005e207c02c849117ae00f400280330102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c3308063007a00ec0028e0300622b844a8895723864a2c42380a31a760914082c6f91cb1028e01e80eb1ad901fe0028e03006219848de40778cc2001402e9345114e253c323806b0f3238d2035c63d04b9018e0348053007600f4377800519fa348c67c86670c7a09e457089512386018c67680eb000a33e467482450df2347a034c57f06e601aa031c2a900c60572029c0530afe0dcc0348d1b00d703bc206406980a63b7401d803d0dde3c3c0028e291caa09dc0348ef31dba15fc2bb85fb0c9d01a62bf8373081a14ec03a847721de3b02033c0050c7a18e471a403d80761bbc02992b1005e4ac4002803d00063adc7728067050a3444077847480cf1f04033403da56200f4035806880df001471982851a4501ae00284771c6623246914069800a16242bf85770f82161468681ef1d920a14033cbf10db22ef201ec0ef007a2f42017c02f1db9016e7878edd08fa361202bc03f2386091c8c88065045e0eb43df87c100ce1c7c66286d11289014e3d1803b800a38ec02b805b1da600ec78d806f0c3e37440348eb30c9201ac78381c511a6483c0298e69014648c2029c05700b63b4c01d8f1b00de01ac783861f1ba2001471d80691d6619240e288d3241e014c69784c70b0a15dc27883c900fe23946fe81051975014e19e897100a63d02035c03b00ee3c6a034c03b1e36015c3d3801700b63b4c01d8f1b00de015c32687911e8219b430f8dd1000a38ec3e287c30afe1614783852509fe01a453d88e30c6649c433c8e6904ee01ac6978047137637f418992f280df00ec78d805b1da6015c03780a38f221e9c7a084ff1e0d01be01d8f1b00b63b4c02b8beb00de3cdc334806911ce237c03f8e6900d6098c3e086d917e101fe2bf8585079214bc3c9852680d348c41f58e6900d20f246fe406f802e00ec78d87c50f8619cc4fa869b0c65019e01f91912386019439282468077016c769857f0b0a019c783803b1e82149427f8beb0076019c02d8ed31e0e3d0427f85850afe14940028e3b06d615dc30f82851ba234bc07a8d61040207b45b8403b80ae001471d803b04f20a1473488e51a5d00ee0378f3700b63b4c0338f0700ae19940028e3b0c7a1e1c3478f3f12a2253c8e1920f0076081c2438dd11bfa36540df810b064e01d4440818d1cd213ec47293531a5d01be02d8ed300ce3c1c3328057000a38ec3e187c100de39a433f807f064a23943c3877f1a5e3cfc27d828526a64adc994407f802e1f0c3e2805b1da6019c783806f1cd248bc33f82390d0e15fc2c28f410a4a13fc3d487350cae32ec75984c71ba2187c5f5406f800a38ec31e827900d601bc7a09347256e4b5a037c06b000a38ec13c86650c7a08b412e894f060e483c306406780b63b4c0378d2f000a38ec033863d24be017c0028e3b00624252037c05b1da603bc07d861280cf015c0028e3b0afe0dcc13c82851cd234bc0778071039e027c8aa927b0a75016e0028e3b00ce01bc78d827900b501be033861f1ba2015c0028e3b06d615dc1bc85850cee1e7479f830305b601bc75984f7099a28cc34d909a80df005c6e880051c763cfc16d837906d60c0c3e287c30aee161432687a70c663c1c27984c91465019e02b806f1e0e019c3d38f1a80cf15fc1b9853b00de3c1c03f80671e82015c0028e3b07ea18643cf83391e7e374432391c9007501fe0378f0700fe028c3ff8dfc814715fc1b981550a7501fe7778eb300de3c1c0338f4119ca1f143da87bf0f822fbc5f8807f17ce1104221843b1e5e41d436686f517660fd432886e51e364a146fe8f3f1e6e262c38286470fd224144a781070982141c256407f800a38ec7598649007e019c7a085890aee10e423286f51e36198c7d540778f4e015a037c0671e8215fc1b983790b0a14c40378dfd0a52140c4118e6906760c4c63c406f80de019c7a0807720be3c6a03bc0051c763acc324803f00ae1f0c3df8663045223849018f3f1ba2254417a810b037e46440ee8065009212ec7f4861080df019c03786850cee01fc73480a300ee34ba03fcf411e3639a42988dfd0a060c4c42b807f0f5101be29880671e82001471d857f0b0a01bc78d863d268e253c45381191bfa14a495188231cd10466033806f00ae01dc69780a30ffa39a2051c0051c763d0478d863d268e00c44ab928b00ba084203bc057008e26ea037c7c50f86193408c91a880cf15fc1b983f10a75016e9588e6880af001471d8e8b00de34bc140805700ce01dc78d863d0346028c76983f11bfa016c0a586031cd1028e0028e3b0c7a0a04018821b24be06ec4a88f072386028a0d1c0051c7601dc78d863d00ce015c745806f1a5e0a047a08663052a4ac4769821b24be064c0d181af129e37f46e8920f021620f49a942958caa3d0203fd0871ba101de03b807f0f5a005c03f8f4100de34bc74580771e0e06ec0028e3b050200c43e287c30c960a54319909b0cf23b4c4858e68852b01fc7a08e8b00ce08e4734830d147d01fe00b8e8b000a38ec3e287c306d60de433a869b0f0618cc79f82fd05ae28c203bc64500ce015c74580051c7601bc697828100621e6c79f8e1b10f2229c96692dd1cd1019e03f806700ee3b4c411868506e60de49bc83f107ea1ec203fc067047201dc7698aa30d0a015c74580051c7601bc697828100620dcc1bc864b0c9a3cfc7598e1b10fa) (ReplayFast.packedGroup 6 0xbec01b8c370f82319c492910500f6016457286d900dd016600280591cde385c7658ecd1b560214323405980ce001492f89512386016467c8d01109633c202cc6d900b23c8c7414057807600f4000800506d60de446a80570f2e0bf202bc00100c600ec01e8007000201943cb92b100ce00142c4857f0aee161402b8e0b1c1e07bc3e78cf880af15fc1b981091c6208ac033806b00be016c332807f1a023a1474382850c8e25444a7805900ae3a0a03fc06705ae1f3c693406b95d201ac7378d0105d639aa035c283036a343443b8d0680cb0dcc1bc805109c64c7c30c806323ae006c08591a10f160cd2031c57f06e6070429d40598f8a1f041a34041895200fe2cd9272805f17041794001802e0004020803f00fe08e40038687007a00ec3e287c300b21ebc341935b26c618cc03186530cca1bbc0178dd71d0639fc10392b712d9016600b82390f8a1f0c32b8aa3245e0164031c0051cde0a0c70b4059800a00bc7058e83050a340407784871ae100be0028283050e38cc67c80ef090e35aa000c07f2562005c020807f0472001c00287c50b121f0c2bf85770b0a00040f78665005e1a0c319863524be253c907820726b63752017c5850b1200142bf857703de00bc2928bea805f001427d84ff0a0238dc1978dd4800300f401f800506d60de4000908705f62f0c00b803d00fe1f0c3e28239007e000432b8633210e16142bf86830a4a010401792bb00b101860e3898080b339bc16a8daa805f00bc7434001802e001c01e807f007e08e434387c50f86000432980610c65000601e80070c7a01fc020868700b239fc7628f250cca497c16b8951129e470c90787af048e081c0008ded07d613ec1974059802e00141bc836b007a0bf4003863d00fe010401f82390afe0dcc02c805f006e199492f805112a2253c4ab91c3241e4a2c122820700ca34f46eb807b0216018a032c01704720b5c7948d591be6349c03d810b037a05240144059800a0de41b5803d05fa2f0a020c03f000e00f4002836b06f2389473b863d0506022c75d925f12a2470c4258db7210e0bf40358bc2807f01fc003803d0076016474d92b1000a389401f8e77050618f43e187bf1d7621dc92f82cb00d625448c8806509761d3c3288ef700821c0476c4059800e00f401d808b014618f402c8e6b1d220a0c332925f12a2253c4ab91c3241e4a2c42582071e52369c6ed84551a0d016631e81031cde199402c82851a021a243328951129e4644907884f040e368c22a8dd680b3199431e82d324be23846808951129e368c052920f00b1040e31e8283063e040c08282d31d96041c01f863d0f861efc8c891c300ca091c25d82cb0e9e194476280410e023ada082c63d0f8615fc3df85851a1a349c43b925f059625448c891c300ca21ec09384bb0e9e19443c08d1f0a4a34ac35d84ff1981040e141831f0c7a040c7658105020f25449a387811d99041641581051b55040e141882b063e18f443b925f059625448c880650976041407a8102820b15fc1b980a50a75040e3e187bf1b9234d43a781b30ca23702052c10b037a010c0ee40a3800a16242bf85770b0a383c0f7863b000a382c2bf8373081a1f3c0778cf881174ac403f4085a392212a03fc007007a01de5ec800500fe01dc705407f800a0a0c13e8e0280ef0a0c13c8e3e800f00ec37e800680d739dc16b8efc80bf3b2c16b8e6e80b739ac16b8ea8806f001401b8e0b1c6a0b646ce4037a4420b5c16d8da2805f001471b82d51b99001e01d803d00b6001c72a80051cf638a468d828106e60de43208f17005e0fc46f483311fcd00be01d87010dde00ba003c57f06e614ec11c8d1b00f6001c1f888231546146473d8ef3006e3a7c32b87ae806f005c0dd80051c520a042bf837310560c7c6de8f13021619447858e0d00d5001e03d8239000a38a468d80311cf60a04760805f006e064c0458837106a470c9078e1b1e26001c74f80a51b7a0704779878125ae3c5a003c017047200147148e7b0f8a1f0c1b587bf06f2421c32b82fb1b7a18cc3a782d50d061e5c25d8f17000e3bca01bce7b1a3600dc0028e291cf60dac1bc807f00ee421c17e8f1305ae2ba4028814f0376138c7794077800a38a473d836b06f20bec03b407f800a38a473d836b1b16042c03bd36b1b7900de00b8d1b1d82017c0028e29050215fc1b98e9f014a36f4085803700d7353c02480638052029c2064037800a38a4140851f006e03cc76e4037806e489c708405b80761c0437780ef00b5014e02e8d5e807b00ec380803b00a600f43cc8066807b018c01d803d0dde014c03b806b00fe017419e80050f6a02141168951129e255c8e188a7251608241cc878d1c6e338c01882471282022c15a91b1116a0c640d287a51dfd0216029803b007a1bbc031807700fe040c52780a300a600ec01e86ef00c601fc3338231238602144a340a3807a014c031807700d61f043aa8bf0810b00ec01e86ef00a6018c03b807f0f822fc433380050f6a1a3c4a78957114e4a2c10486d3052238cc66f8031048e25044238383010901fe03b80051c063974117863d00fe1984570800912a21e3473180a3128e1a8408240a38e0a1e647304077800a09fc1428e0280d7018c029803b007a1bbc002806b1c66397431e805d04b901ae031805300760014051805d00ee01ac3c68e368147)) (q (ReplayFast.packedGroup 6 0x201457f444b8dba49a2114c80d0aba34b41a787710db61b7405287ac83032024114873f0301110e24f831a82bb14cc0ae43758b420dd2220c34122a50846405821082f70d3c0bd41cf8026073a1e3c34d078d106e2e78eec834f203c0d3412788b6049a002c0051c5d097e1c4860a846308c412f4419873a36d2206ce31172d0fe60f38fec87eb171c80843f387423a621eec84907b90fc61a7915c8117203404543eb8726410a1e4c2c705250df6404904286f31cfc7d7437790161f820eed2d103ba2bb21abcd6f0182106a0a8c015004a05420d5c29704c505460a881aa86931bd437e913c868f0d3c7e94331900a1ba2197c80d08ad0c9611c823d069e106218fc6df0e050c3e92a877e86171ec437587f88607260c68c42f9856a4272178c1e505e10bce2e087f085e31f041d4917485df16dc1fc42d7851e484a122d1b1036b264c0af41ad90ca3f620d5c239046e06b40da81ab03b61e6c17941ab852e0b5c4d182450f3606aa16bc2d7047208dc72f879b035626b20dac1ad145a0a5c3cf879d036a0bb614a89ac85af281411289a4836b08e411b81b5137a3d8c4e782ed20c506d609081b4835b0a5c0d682f1145a0b5c4d681b5836a098e8318a66836b0be44f781b50a6214cc0e9817514bd06d611c8237036a3d347a78f5504f2098a0dac239046e0bbc80c902104fe06d2177c277050a0bba17cc629003a29f42b181d302ea1a748cc85630c4200541f992f909320f8a16bc2d71372076c2b18a7c85af26b40ed81d10aa608e411b906314be05cc51d82d705e7397c4f742d7846e1e3c2618a730eb640a481b82d720890bc6516812113850bb6298853303a605d44e6429594ce08944e141ad852a0a5c11c8237145a06b41a282ed205a40647a78285036e0bbe81987a720610bb63108015046e0bb47a68f5104f23d5c34e87a7263e3d547a984c51eb10bb60db827704fe406c81081b58f4e408a0d6ca05044a26f20d5c1ab035a06dc0dc8f50835706d47bd81ab1ea906d60da81a9206906860d082ed033a06a480b42ed83423d540ca8f5a834306b40db81a11e950bae35d895c85ab169c8b442d3901e10f2160c75b04550aa62d285550bf10a5e8fa855f14990a5608e811f137d09be31780230be6494a131c7a71ead09760f085cd049d05ee0bd932c849f10bc84042478a4a149c3a8815523f9091611c82371cbe26f2117c5d7229108b600a80250b6a25ca115c2b5230108a63b6876700b64d42108c6c104221f7c2b8857d23260d9c357421186c60dbc8c985750d5d021604291e082cb106c0b28d6e84131edc2cd88ca840f17540a541ef80c221520eec0e3002d073e010801b0231071e3dc847108ee232c4c987ec838b13cc93284ee837b175c3fc409b8b564b2a04ac09b012a00a20ddc7dd0ae215e43f1917500f5029e3bb817b1c8101260538049002d06ce8aa81af86c607fa05bc0c1016e11a20d3c7710bc50696352867d0071068e38784db0e9d065e234825300050606821935106ca0d8c8f787fb0dba016a0aec4a90b7a14420a5c5a7093a17fa0a4c16d02ee031a09fc2ed0a1a4baa093c6a7015610da00bc017052d046600b82c08217005c69f4107802e3372082c0172555040e00b922a81d3005c64040d7802e2ea2052c0170e69028e00b8180811f005c06b408b802e0d5a042c01713c901fe00b881880f7005c1bb4077802e189a037c017269d01ae00b82f880d3005c3b54067802e4c52032c017027d018e00b931a80b7005c3a54059802e4c8a02bc0170e75014e00b919c808b005c397403d802e1ce201cc0170c6500a600b8028806746a43118436805b00b407d86ff093e1c0437d80f909463e3c89d8fc7006646bc88a80c100b6428a019d139050a09fc14390a321ba43dc4db88750f5100b6895802d22761bd437c91390066018c85180c1016e023c88a8f8f1f8e09fc86e8fe5034e447a019d141225618042f78be0805b00cc89c912b005a035401e8f8f00a600e437e80452146016402b405f8bae1dbc3fc4057806244ac3c4911507fa3f6a022c0c1164244547e380ed244e4072019c02d00721ac43438032805b1ac4804802d2272011485180c100c90116031805e805b03bc7c7912b0dfa45042f7802c80731ac489580d5007244e437e9141007a3e3c0298fe521ba09dc13d90a321ee03045908b2510ea47ec1779115089611a489f904109ea1f6c3e484cd199100f637e86b122561ab407a90a30c023f1c02c8447053230c42348197007900e689580630c6e428c060911500ae3e3c07a80451f8e093c12584790072196488f913f1fca03a486e904104fa0bc487b405784fe43747f2805680cb44ec89591150886402407780eb085611a46434033a27644e4895805f2146030488a84430066402407780eb085611a45f3403380663e3c07a8fc7118211e4333911f1fca4372031d12b04f20a1486e8f8f1fca03bc01e405f80b63f1c07580f520123e3c4648031108e447c9458fe512ae264486e405b85322ec202cc6fd0dfe45042f7912a80a71bf48a086f5227617bc01e802d869203ac86e8fc7005a111c3c48495222a240c060883f00a6428a01ec03d2012015e23c911e807b11dc23e8ffc807701cc137403789c60704285400789c6475a000c03d000e01dc034803d00ae00ec003800125621e5c002837906d6) (q (ReplayFast.packedGroup 6 0x99437d8015003a009401184f50d92034c7d783790f3e3e347b185ed14f9001e04d800701ce2bb407782f1024b1bf47b940e782a2039c003862f0c5208e436f812521c9054600380fb0dfe0bc2092c0e7000e18a411c801d21aa11f423b8ff1219603bc8d4869d05e1039e04d80070c5e18a400e823702a203541fe80fb15da1b7c0738003226209e4243912d09f24472073c00702a203541fe80fb0c5e18a404d8aed0dbe03d419c847d04ea09e47e590ff22861bf42f985ef01ce44f414b8125139e02fc54141518136001c3178629046e05440d580fb01de03d48028fe315da45f4120827504f21b7c7fc900b0dfa17cc14b85ef052a0b544dc41ab800e0bc437e86ff227a14ec14b826305da17bc515832504ae29120a8c007047208dc0a8936905e21bf437f86eb0a7609940734151800e18bc314823701f603bc7f18aed04ea09e436f8ff920161bf42f980e789ea1e9c300409b800e18a400e82370046039c04d81ab02a203ec20b841f200a3f8c13c900b0dfa1bac2f9900f061611dc8cc8ffe883f178c4ec44178356276400e802301ce001c11c85e31fe105460d5800705e21bfc0a843fd800e0bc437586ff04c60ce413b8f4908fa3e5a19cc2371fc611f485842f1847208dc10741518356276400e802301ce001c11b81510bc63f8a0a8c0070356098c14b8585046e08e49b4824102a21bf429d85ef05ab0d4451b4263847208dc86a800304ee3e220d5c09b003a008c073862f0c421bec366826301fa033c0d5426393b2026c0d586210c5e1b341e2838f0df61be400e802301ce08dc5128a2d01be09047f58003001617bc20b8a668137026c0d5420f8e1a05460a890e104ee3e4a0a8c28504f23dd2092c6f50dfa16cc3ce876081370e4c7d78239002a08dc8be92fb01ea03e41a4923f1cbe1e7c01bc42b0211001e0038813000e1ac489e803726a2104401dc15114b100de14b800701ea45f4526809d05d9001e35880070e020ce401b80f50076293404e8d05045a0bb201dc4690c42005400e82d5243610542ab809e806f283c512828f0dfa1c04401801d004600ec69c846901fa03540738037102229cc1d0815f0db2456a01bc2370472397c5078a6701360f141f08363071e0864516803704823d8c2f580028137283c536838b0f6e289414789c305da077c8b18a3b0732095c155889f10420ad41a88a2c8077289438086ef0c5208e400e80eb019e205c176826324ee4a3c5769199147629cc12b86d9041e4332003c09b00761ac4092829709ea0bc40038339941e29b435d8a52800f188400a8025093e0f1418d83e1071e1a7c19c84e3000e4be498f42f1847208dc13182ed0752176c2618d511cbd04968c3809b007608e411b8125083e1bfc24f8f630bda0ff2092c03b09ea026c11c823704ca0bc496986eb024a397c7b18351037e17b41ca83e107f9107e01d809b003a008c07389d901fa098c06783fd0bde17b42f1900287fb2a6c1fe8a1e813700ec07d80ef149a027404d860109ea2bb42c2409b949a027407780fb0d6218bc314841f0e061b7c576858501de18bc31480fb0d62293420f87030dbe2bb404e809b26e90ff635d8a82861718bc3148015003a0ff436f85d70ede147c8d4809f0aa639044dd830a8a3f18bc31483fd0dbe03ec20b850506c61dbc13585d701de2bb437580f5003a009404e854f030e0c2c3d4852906a60bd42b9820104c5105e00a801d0c0215342a4809e87fb03ec3818015003a1a7402f809f0ac213d201dc6b1047208dc1fe84170de21bac28080ef01ea147c0018feb007611e4847403b846e14340018629003a46a401d840908d2180430190a68a3f08dc11c850101de03d429784690076111c26c847921b209e489744d9a01a09e47fa4447a24209e486744178d6208dc85d851f01f603bc07a9137202a3f3c14c8447142e11e4234803b22490ff611c83fd01f603bc07a853d09b2401c7e1841721b1136607d80ef01ea1ac411b847d1f4213642238a1708ee11a401d90008a7b08dc001847d1fd50ff635886290472007411b8501081e1bfc29e85fb08fa3fac075850d08ee423c8d487a707fa15dc30084690c0717ac54145fb846e08e428086ff0a7a17ec314801d2352285423e847705323ef407590008bf708dc11c869d0a0117e61c783c48a7b08e411b853d000517ce89a914b08fa404a26cd01305323faa137c39306f9026e2d581e30ba61f0400a80250bfe026c07c826f1c3e13644b945e381be28922c4c3511b05161e1b885810fbd16164ec92a914cd00ee314803a881f103c863907b04ee3e0229dc239046e43a485b82771f3514be29d8279225e3f2429791468a7708e429d457f84ea438a2bcd0fd218e09e483d4577847208dc2b7d0df214e09dc7c8453ba1d243647db852f8532111c50b451f847208dc87590bb04ee3e7228ac38b250a1aec899450d80063ed422390b68a1708e411b86f90dea14062c38d9720da09fc85744f589ea299a092c01d004a049227fc59522ae215224dc5d50936145227aca73100a29b2277c0c1009e13d2266c5b100a639f2263d32f264913168f292e10ff112b603e9198893b158c0ed44958b3a048426944758b5e1cfc40993510d8a1b043ee87a906ca1a54321803888e3167c217856e88cb0e4c3a441af842e08542b881ae88b7004c007818c88ab) (ReplayFast.packedGroup 6 0x142c29384d115da29244848aa1122a1d6c940419d8a7a04ac09b8117075a0ecc3db819d09a22424487891511de107c261c0b30985107e27c8a69025604dc1d7815d02aa276c0d7c50b035d067627c8a9113c2142c2938aed1486107c54a875b033914f652d84f914d229bc2de83b3075e126c963853d122e14440aa803b13b514f61d683b304e6133c3928a2e893702cc06580c513b6023c9698a55077328441d683b10d76114c47789890bee29d2102c4cd00da14f410283398b22164c53f420580da133424d8193040a242453783ad0766445c08b84d10671081629e849b0b9207841d983af0762245448385110772081452a43b9a2fa29ba102c205222e29ba102c0b3022e08e410292f709260ee45494205875a0ebc102453d893617240f084f9075a0ecc1d783b1153a2a44542917d222e4bdc2cc8239022e13444848915120e1444102ce8f040a01e46ba449b8b9207841d983b10f6e126c8b592c70b1e02cc296c90711d2130e1d683b11422130c52a449b8b92126a185c4f915220c2c51c44cd80da13e42da858b019e45ac8be83e101a204ac1ff84cd13ce2a742e28a911472078418544cd899a276a1ffc1ff06c6142c10a81b302e20ffc047450b81ca142a293d28f0352142e0718028899b16f4537849b83c2296c1858a2e87d7166c24d430b8f6e0eb41d983b10b361c94185406d80da26ba187c1a9074a16c410a915502fa15f40a8823d082906a6072920880db01b44e2419d8b7a0ecc1d79281090e20b41ac92fe80db0fec2de830f035205640ad815514b6276c51e92d3074a29d410a83eb00da29bc07280e307fa28440298a550a924c42036c393222e01fc03c806d03390fae1f5880514dd06760ce83ad075e3e0c2718f84883f2a4c4028a94861f107c1fd89c504460ebc1d985bd0a22246c417891711d60c3a1f5c80307d50c3e40185e70bde276c1878a6f100a29d44e88556861f0eb41d8917d099a0c3a20fc1a907f6271411183af076616f4288882d127a245c4c188eb075a0ec420f917d01660c3c2c9853d08a5107e20f89da89871aec229441f8b7a296c53788490b2a28bc2f88a11070e124494287d514aa1ac41e280cf07fa0d8c69c9154882b014c4bb43ff8afa08f21fec0e509850a5e1478296835306a41fdc4f914d106a629384bb09f613e41d683af083e0fec74b8e8d0aca10240d48d0287f7149c20f84bb09f613e41d783fb0aca3ae428581a91a250fee293841f075e0fec0d4c591075a0ecc1d7819d03520ff40ae43fb87f63ae420a8d0887f70fec1ff8d12883f16442e387b9075a0ecc20f450b80e64c84296441f8a16107c484855485ab0d3416a453d8d6224dc50886bb14dd149e29389db0a9a14f453a455795da03541d783b10b7a123a2a6c4f90a9a203454f454d8a9a29d22aac19509a115362c885bd10060eb41d983af25a605540ae8917105a09cc49e84d10be2045c4e2854989260f8452a453d84ca1b3c22b875107660ebc1d885c50a1e246c417853b956a123a297c25705490126969917d222e0124576452789f2088c53443b9875a0ecc1d883b88a3f0a3c961450b87660ec43dc85c7120d13e69288a4e89eb0c3c537448787660ebc24343b98b32113c1dc84d0886710cc01c44d9875a0ec42cf922325091336059844e883f0ecc1d7841e8987038c02983e08187155406144478f720ecc1d8844689370eb41d988550e4a487a182d26f0a4e1dcc1824487852a475223bc817079511d604e817524de1e340ec445d857e36ba223c15f0b96416a20fc295122e144220bc7190faa1ac44e543fd922e09cc26843cf8b4e126a1e5c5d50b5617fa19cc9af14b64a0c4e24325813a074a189c09d03ad0c3e52a92fb13890c2e826892c85e317648cf42eda1fa3e5413d90e285ab0afc1e5429787324a8214ac3b10766232a131c69d092e10aa11ec151160e02c211cc12b02a108de22e8f64821f078c087858c845b437c1899058803f203c00f42298ca21a9c01c4007800e1332103c00708e90606003818083bb001c11441ab800e0772024c007009102160038084812b001c04a4149800e05220d2c007034905460038606818f001c0634017800e005a081c007079d03a6003871281cf001c08140d7800e03a2069c00701ad029600380a48147001c7dc409f800e028a047c007011d022e003808a80ff001c03f407b800e01ea03bc00700ed01a6003806880cf001c0334065800e0192031c00700c5016e003805a80b3001c02c4057800e015a029c00700a5011600380448137001c4a5403d800e00f201cc007007100a60038028810f0e9c136403b83f207ec1b18571043100962d990b880470e848af401d8baa00562d484a524c5001e4f78a0f0c5e18a43108239002a007411b809b000e1be437d86f50dca0994012802301de00ec27a86cd01a646a404f9277001613642238479010d034e07a80ef013a0bb411685b50efa15f40d9403b804603d48be80ef0136001c01286fb0df208f411b82ed24ee162400582411459008e04d8007004a1be437282650dea18a411c8631046e142c72f802309ea45f4176832506a200ec821873f0aba0d8c18787a8804b1bec37c862f0c42081c2ea85ff0b521b32011c0070df61be404d80150046009410385d50bfe16ac0694025846e001c37a82391cbe142c04d86f90dca)))) (q (q (ReplayFast.packedGroup 6 0x276a14ac7e5100600241fd859703be0ebc1d8843d08ae0994045876d0d9e253434d844d092e0a5447b853a892f0eb43078609075e1edc403899f12a63a3c75f865b0d16391413c8e14889b46648f5807906390f263d5869b079200e2201c0a50f561a6c7ea8038858f1dc475a857b058e063c93486dd0db6016c8558038858f0b1c9b643ff8aa633cc208874106a2016c3b987ac83771efc76d841107221d042b985710d8a1b040dd807b06da0a4c3fc86dd00b50fb610386c50d820eee3b987690071084636d821086e70d3c1acc2bf071e3af2004c4f9001229a2178c4970ef9087604f8214840b1764033821c8157030472f402f879a098a004c9c5005e29bc0558009040a02ac00483730b6e45ac8be911701560eb41d792fb04724bdc4f88b6d145e28441208a4f07da41f2055c02f06f229ba017c009005e02ac102c2f1135d02ae3e38531135e14dc1118a4f14c201b44ed402f815616543db800907660ec42f0802f0776260448381e107fe08141dc835887ff16541d883b30f6e00242f080ab0776260448381e1005e12ec1ff43bb805e17b42ca83bb03fa04ec1c087d30e32295450d8a4e87ff162c1ff43bb805e0eea102ca8913be29fc1f78533150100be2f585ed0bc216543db83ad07660ec4017844d040a241c474844f01664b1c2018855141908162f685eb005e07841028a191446274c29983ef143906ae1d481aa889b165401787b7075a0ecc1d889811312241c477844f0166288c226880d1d5d113696381e10806274c29983a924aa28d4406808b0e4a195c79d4403842628621eac04d247d0eee1b98a7507de0eec2e189da87770fbc2eb85950f6e0eb41d983b114b629544ed85b5162207845088a2f120e1dbc1c587251212260426a87d3022e200c93691508157002405583bb100a17ac1ea420583fa084c10289d287ff29fc4ef83eb83fa084c102c36506c6032c062820487ab29540178a10877729842998537019e296c10989ae87730f8406785b501a204ac1ff437394c214cc52d40ab815620142e085950f6e0ecc1d8837303fa34941b183810e3249543e9898106b2241a1b9c0ab0012296c20f837286ef04e455392c702a205e404881d286e714c4084809d06e604e455392c703a605e40a84373900a17042ca87b707660ec41ac890713022154517435983c2276a055c0090a6226bc05582f18a72296a055c2230f8e276c527806d8bb2212425785b103c601b473e915109e207ec3a1836306d60f540d182190156019a036c5d9095e04cc0a2806b12fa019c01483ed05e101ae2ec84af0b62078c10b91550366019c1b9933c80770a3c011402f8d761362004c06d138a00241fd806b14c20ee41ac803b134e0d641f0803b136a2014017403b87c2165440285c10f720ecc1d8803b13b60784483898106ee0e043ea8a110d7629521bbc03b13b616541d883b30b821ee40f0890711d20f8426181f8807705d492a927700760db41b1844c86b320142e087b9022e128402884cd14b60fac1bb83bb12120d640f0898f0fe2133c09c812b08062752267c6d91351133609d89ae8943045c2508a5b129226ba186c5d90a16085c18681b289430eb41dd8e970a9e154c4d944038a1649da1dcc805044629843f284a107d6276c51785d9071e048c1e28a55077207fc0fc85750286100a1dcc59501660ee2250ca5b0f721654111819314c217041d983b11092276c517930b070e28f45138a11073a0d0415a828f12b215141a98e74893712842f8406b80d629ba229c3ad07661644268406b87f627142298a55092601ac1bc8a5a88a710e427a441f82ea495493b836d06c6107c01d844da2a2032c2b981150a15107e09b812b0a15100e28581af22aa019c1b780b087770ecc1d8859b16e60dde1d683b30b36134219cd13d0f2e1192186c0c500cd00264e2806d09f2002453a8a6f14d229842ca87b707660ebc1d8876f101a017c22b8a270d9e276c2df80df03c2117c247430b901a14120d2c76f065d05fe1d783b10b7e1222091c4b702fe04c4091400990260c2c89e80090d922a22004c30b0012109c54040098726410c41c913d0b6e00241bb92f680d7164c1d683b100d64704227406b875a0ecc476890d0775002639986510c2a0eb4004860f075e1dbc02f81a500d61b8488691092192442c3ae840312f243b446f830d04fa4d12185c43909f20eb41d983b1126e0de47d7806310261ac418587190672133c48788ef089a124c54b819d153d0ce65468a95033b1b7402f41778b7e122a036c9c5099a01b427c819d250607f4109836506c6032c062820502ee0ce4543859315390ce627c85950b3e2a120bbc0b309f20eb41d983b102ee2a7454289e714421edc0f085c90d76241c474845282ef02cc1d983b10b7a0ce40f08a6f0f6e14b20b6c16d02ee054219cc49b13d10816694850b011e08520cec06d099a08140ce830b0672296c88b917d022e02cc1d683b3075e1344484890f122a23bc940841f11a2277a20fd117025645f40599317075a0124293841f0eb62344520441f875a23445444339a22e04ac08b931709f20eb41d983af1522279c26880490a4e242454f8a47122a171c3ad850e861713e419c8a910b322a120cec4f9033a163c2b38569251a45ac1858a9c833b13e41d683b3075e14f408b8137025606744f48a9d1526) (ReplayFast.packedGroup 6 0x30aa091c5d9024605ec06580c50a160716033821683731edc3928341056a047c47e417b8bb2048c0a181af00ce142c17740dda6162bdc56f8aeb15fe2c041cc85bf100a1b6406e87f081ff177c5e381a50bbe2f1c98585d900124b2427d80ff044a2dac5b08b4513822d545b4842f0b7e1ee41d086d9100a1fc447d8993132a265c4cc80d5130622dc4178911042e12242f8815507ca14c40dc853916c612bc29282470ea20d541ae82bd05760a943ea88cb117a098435986b709b103fe57b8adf15fe2c04402815f01bb264c054c98300df4a1456c400982f601bc4098f71222e045c8be80b3072616dc0b187bf227a20e439690430d6202a438c918325de189c07f8397038a088c5c88b9b174a2e345c98b9d085e250c36c828f070614e447488ed11e610c44c788f5121a226c3f985790912134c26b82a10e1219b406c80dd001107160b18af715be2acc5808943085e037c927406f8f7e1764037810f8b6e45f498b8631018a0c34033810f096e049c19c84650f0214a2037d30b0bb207940bd87bf097a08945b58b61168a10bc2df85c90db2164c037880302be0ecc4cb899901aa20bc4889155091217c41b183e50a6214e45b184af0b5e47e4292858d263a1a9c1dd406f96c207145b1853900dd07162ec81c480df2d145b586d9261617243dc8b5516c618e45a7814d0682047c59c82b50b2616fc21785d9051e0e0c47e87190e4e1c7c31d86b10d8a08dc371806f1b5a02cc46688f3128508de8208dc3207e153c4ac8237098240ea037c6b1051e0ba4371806f1b5a3e8c81788cd12b202f405c86a3095608c231dc51f0fb603548484639882233cc3a086c50d82016c1dd86950f52153c5af44bda61617640bd8af715be2bac5808aa50b260e6421785bf0c72057c1d98993133203544759313122245542f8836310262bdc552904315f212f446880bf15b118e63dc8aa50bb2200c2f68639038b410c25785af0e9a1cfc2a28363038a086231ccaf726162bac57c863901662b641cc828f071206b457384110d62250c479889b261d06b61c481df056a06b231ccad915ee02fc31c84a315e918e67df837d8a9e2bd20bdc7bf1012175c02f843d1ee216dc8be9117262e216c0bd837c846708cc0af463795ee2b7c55986338ad22c020a1c38f028607e2318c5d90f7e44f42db917d262e049c087830c8aeb088c5cd42efa2aa0dbc2ba81b284a333cc3a2803880970944027804b05dd18be1f8926a840b4b64102452b868e37c2262c5d704d61312191cfe5136e0c8c29542059cca3924102462d8b5e16322bfc5411f2915e62df9184840b39946cf820484ef000c2bc8f7904ee42fa2bcc2811edd13e62bc857f04fa0a0c83642ed85da13e47c0827f218d09d6001862d050609d4869462da1e609e485f457f8afe42ba314d05f0a49136e3e284da8c4f079c43f46218b2a164c58941c9a096072230fc5730bf6453429243f1870e0e145b440a787e21a740534617856a046c8cb46159932201464d461398ba201462d4611833a084401c41bd814a06f2307c7450d361eca306c4af0a4a01f495741bd8a8a1dbc40687a90d3a06f2305c5bf085e124c245413f8cda04fa0dec545095e175c3b7822f101a06f48b685248c13165c2c88b628c0f14a4292817911b50b9e38082e6860b05d42ec83048c071d44937417b83ce3b3a023c04700a2074a057c6ab015e10da053c0a7256205ea22ec34d08b9178e2f189488bf715cc58a45f38d5e00e22f1d1e91a49178621a805289f313e417642ff8f021e3417f42f58f520bd43d845c987424d2a2d5c3530f6515d62ba80b08043008425b8f2a829f00440a782ee8b0b05e42c245998b2216622d4cc991926215462945a78f0e20e22a8c5511a9916662c98cca862b095c18a4589974a20145d140958052154c6a6878d012916160b780288aef14e41194569873e037c1d940958aa200a404a93008acf16fc24984fe8ab70e841d942f986820be224dc49b1285155e00d800f029d0436010810d2371155649d88eb004f009c4a1437d87263b541be814e81db03b426b454d8d061dfa2a4cdd9132914f60cd842a8a7704f4066452d8942136227cc2871e1113d65a58b5904ae2cca278c7c323b513363b18935099906c60af8b82801300240d84231801208c2006c009001913be004882889b3002449844d58012251a267c0090c2d1336004892e898700244a244a18012209224bc42d08d5123e1e6855904c508ae1cc822a889f02cc1de844e890f1b3c28e4417882e1f4a229c8051951113636c803a888f3e644a143fb81aa48b21d9c6d90926439a1d8c5d50b560ea440888c30de21f7a1d7c24b1e5a13ba1d6c1511eed0c4e2d680c707b2261214ac681089909261248d32837720240dd417f8ab60c4a004c00907f605fc2cb81df052a29d42238a26852b00241fd822113b60fec2df8009044205fc2cb81df07660ebc1d88aed01aa203413284570d9e1db4247882f1256125c2268ed0807b16bc01e876082ff200c00483fb0b2e077c1d683b3076217b42f785e5052a29d43dc8805120e23a44848a6f02fe0d8c82187e114b6295422981ed089d05fe00483fb044a26bc110829514ea276c1d983b1262623dc3dc85e50bde17b42cb81df24aa298424387e702fd0a5600483fb0442276c4018dc707f6179414a4497887a)) (q (ReplayFast.packedGroup 6 0x4b0c06a821522aa05f42b8857d02a208f401481fb008603f425186f10aca00b203fc1a9061e038c03f841500a60d940658151013e478a306c3a503c618342274645863a009c3228d8704461622322c31d004e164c00082230b122e7c5c989371f5e0de48be86b10e322e740598643a36610c6218890e8c8346cc637463d856a18ee14788fc863b009c4018001261218dc31d863d0e9a16641128b6b16c62d545a2875b02b636e44168995063918f60138225169e2ce42f788031656090415284a30d3a000c956824d22de1c0a31dc0010c7308945b24637844a1422318c241068a406a2ccc3910e8210441a682bf1d39126e84b85590b31114e39291b2889f114c653431d8db2479a123c747171108be075917c809f206c59a4027804e164c0008225009e091c117804916ca16f429b831d0be1091e013804f15da0004123849b0a6e16f406a8593089d126e2ed83a91c622bb42c985df184a329c07186bb250a26242178493065223bc228842301661052123c22516ca2ce45b485370651013e0278f7122fa02cc0008223173e14dc2de8027101644f435882470b26126a027c00104462e7c29b85bd048e013a18ec93911ea24542de880b0422115c13287510cf61b3c1be80d5063a05546dc8b630dca00f2243d33716d1113e24985f1127223d4243837c862b0e6418a4343901a3ad2100c5b10402113c27b42d58e820b5218ac343062909de3ad9244804f000431b863904ee14dc9848593092617c449d88eb0c6245f405980268c6332bc1948c2a84ef000431b86390c7614dc98486410c7a3ebc6c3893706f245f488b91dd0aae0d4c37d80f51586124c3188277177519060f183a50c1a18f63188c450652304231dc001044618dc31c9309174a088c29b8631172118e69848ca91882177c318815f0846264c1bc898320c918de0009309044a2dac5b28537168a18c62c98627892608ca30bc4930eb60b02308c6e902be2d0a306c7bf0726018c00391170c460432006c0bd0ec624d40064599840e15e636286c100d10cd63d88335117e0cca28cc5230a321ea22bbcc2b100a30a229cc455160114b625a936c8a4b233c458450996d220145b544e5966e4a145ad404f809e2e8a260c11f048240aa223c6bb088d0ed61da8980897b0e6412b924c896f037c01144aba11a250a238c0d50ab5119694286bb017e111a218c8ef12850ffe28c932c87db0d0c29743c187421ee48da427184e212321dfc59906f2334a118c23105590ed647a837c875b19fc687401380260eb21d9c7b708e10c8e1918d9a86fb124c2bc41bd833a06f21aac80b0c210ce61c28616861b204c1ff42e98a6a14220bdc39d02f50676406819c858f202c16341a38cae068a0e3c5cb038d0b0629983b482f7056c160400786f21392000c001000e01b62498c86800f0004123800700024c2c2f78187044a153c2498c9916c231b4091806d02f50aae156847d0555001e0008007048f061c11184931735001e1238af7044a001c5b042a595ea08945af40578722015c3ee424789260002117c187009208940e2c49316c1061e2498af6830732444028c8e82d3328c4028ca0828b0f041df852c821f31d49428c1a81ff203413540dd912e4c3a054c5930b222c32033cc45100a311a019c54507da4d42004c0670431001e2ec87bf021d00060048001000e088c5c88b9b174616fc0198ba507421b6440287f11326260c2fb8b8c8067000400480ff000e088c5d192c9006620342eb876f044609ac282836301522e7411785450c1a48f40c340a984462e6c2df8539009f4c445c6403384462e4440185ed04d6141402f8b95072e067436d81bd173a00cc5c9838703720a3c5c640339006067402f86db0ede33cc12880390d361ea42a78b98800f4b2456f8aff1566001c58084550c6d001e06f839f15ee001c40680df00be1b3c2bc80a911ed001e2eb876f03c21edc57b842f0b7e200c02f86cf0af223dc47f88cb10e2129c106815506fa14a2000c0ff00124b24985804f1006048c06e81a5000207140c181448003200c2ec81e3095e16c42a2806d0002163403580e301ca00cc0b4800680d716c42ec806b019606ca0c1c5c10246091c0c185c102be264c4cc8983122217dc2f885391845091e2e08c45194215dc0af41c598da32640bdcc5305f2324a06ec1a501b9013e98580ff00124b2421e80dd009e30f46368c9b0c2a32640af81230b7e2664629891105f217c4649853100da321a027c00901fe10f406e92c9009e4c2c21e81450b9207142a2806d02f630ea0e2c123261617242e0817b188a060e61f8183186905ee21785d90db223ec0bd80d5019603140e241838a7213fa0bdc5c10bb210bc36c88fb02be03544cc9155042e0bbc488836300ce17c40fc8043036e03f43788f9c809f002496480ff01ba05149858805188a1b642e485c10bb2013c06580c500ce30a410b80d502f5013e402930b188a1b642e485c1009e03540bd8c28809f048c98585d922aa085c17783630306019c0fc804f008603f437f8be306a608de5618e5e82f70a3c7554145a61631dc6238caf0246051462e82f9194615140368c90828b048c9858c77073232bc2ec85ed0c260e1c0a280cb018a019c615821704320a3c0728363037201fc651414582f6328c2d8897703660514099850a82f70e1c1cc81b9051e) (q (ReplayFast.packedGroup 6 0xecc2d081f280af202c02b42af87420aba2bcc0df1c4d15d61478b8b179215b40f080df07060bda2b6cbc9056a2f520c8c07d0321149623692348a3f309c5b383b303be2b2210ec3a50439144e88c899688db094c956846c87b311a423583d9086a00a2288cd57254a4962025c3930b6e4a6c0254305860a49da0b6cfd902423d0a034c5b7072645448be806302da08e430c862300d113c625e915923cd13a615a87b92246231c3f388b723110fd636c83f48997204c2cc44b7902609a2034c063069e01a2134c34f26a215e47a3406980d209a216ac11702420b5462c449d8f7212a482d91e688a3458c94785bb07f51126059930483ab1574109813b02da0752218c55d07850fe6048802887d302742b1931887cf02cc96343c782ca15741a8809d22c90efe04e849c825b04b409e80288767309c05f8b66875b0d9419d43378b8a13a211ac23515f90cd637384e10ec10cae36c80df0a3d0c0e2e78302863b38b494243158b8a4c32187c5cf051e0c0e36c84b685ff0c4420d406180c21f52004c5d9001103c60ef8fd9095203c2177c6d9056a0cda175c8710765009e104802682630e3c4e4813105c305440ff4235a4a22bd2073caa515f20484573401f8ede007a02bd13d0d8a16dc108839303c61f041d3805701cd051645088b707d904160a282350232001c00081470aea034e1c787c10752176c9698e3115da2a6422d810b020a034c056826505fe200213bc751065d051608c800704ee08ac024814484ef08d408c87c1000e000411583a90bb6051c9698aed1c62116c0c681ab022609dc2d8840d015e099440084cb24b509de64a8c9918a60ba4649423da5a606a4576817d02a2050e0a1850a846b08d411540579016084402b86190dba021211ad0730231062640681888233001c11a8147023216541df42358232051c11e85e7046908f608c8595028e001c0008ccf251a088c2f38849174e31a403f844118fd08ee374815b04ed04660038c9b0232200c0a38007000218542db83930fba325438c822b0e5a0de46298c93061e46cc636817b1176244a08cc007193604640a382359b0e00040038c9504560c3c636844118a5053e0038b9a8233001c64d8147000e00042e082350446212464a8c991736324c610838b02323b0c6364119857e0d340a781a913260c0c08c4235800e000464a822b18a611046368c9905d201fc649422b800e15d20a7c15f1879051e0038145844a2d82088c4a90862134a06cd269046a0eb41e34027922e144a003c0271006000400387c101b207942ed826508ae1b3c3a88111009208942f285ed15da4b4c5b280d5015e05541be88f9105a11842898b63094e18b2088c00701b2009c40184570ea2099436785db075207943e08593000208942f68aed25a638c406a80af02aa371c195840d1532116c08881470b6202b4082837f070205141be88f9116e20b42308c3f18de08ac62a4147968a2d541be88f9116e0fb45954145988230946538c5718e232741cc828f03710366003814f0376000401380071ee2053c10088030bbe088c2f78ba30312062c0ac8b950212128c34e8ddd17220e644248b9d09521edc4eb85370b7a0e3c2c9842f120e232c48288e911ee245c0a38db907ce0fa43a8875704761b3c1be80d9171a0a3c35d838b12b247c444482bb028908ee3fc87030ae21ac422481fe828f16f41c7859302ba14440a38b9c829f001c7b880271006164c0008201029e056411185ef17262e541a082b5047a08ec5c8423da27a20e488b917d171a1ac438c811701660e0c21782e10a4a114211dc2231746088c5c686bb0c1a2e120a7c20104462e4c1d381e30f82200c0a7822310062e8c3b88d2d0db61b745c686bb12ba2e74052847b00721a6c3d485590211053e1088393227a1b14073c0850dba0fe4073805b09e20c840a7823a839f02940e7420184462e7a0acc15b02b22e520e7c5590f51062615f83a70ee234b40c4834d0db61b7420185650669051e2538747028e08020d7c15502b9001e0008027063a001c6c381cf047a311c0008027063a19140038d87089e073c11e8c770aee32bc35d87b7109205a498481af01660baa0d7c38f028607e409881af0a16059c07e84a319210bae249842f02b612a42c985df12864204474835d11660c543e6423d889e21240b4880518ea056c3ad8461105a26548f386d91889073e013831d0c8a001c6c3884902d2000422785370aee0e3c9848593057e0d340d4842f092608f465781190e32213419689870166243476381f882330e3c78c81cf0232054428581ff0ae20bba086c15b0eb636e2003c2eb063a078c0138593000215b43df839300c624dc7d78379222e45f400386230d621c6496d8117016604341cb86410c7a32a43218ca28c83164c62b8c550862292a31ec7b90b2618f44a188e911da22cc486817b0c8118f66128c71193a31041c183410c7915b630993090aee113c2b68c7702b632bc35d85df188e1f34306c28f056a0e0c120831524c222d22b6c537100a31d40ad817b0eb622d445c891d0a2615b41e08c4485d70c7432282eb061f018c31183930f7e0e940f19117021a001a175c0270c26009c18e86450aee0004306807f02d20c3c1758cae861f0c743228027092610bc2bb80010c1a14dc984823d8bbe2014622807f03520e941d0828f0db2) (ReplayFast.packedGroup 6 0x1e443b6878702e2466436786db0dca2bb42148a8b06fe0e041ca821303fa07d213dcc0917721aec5fb41fd985e330c35d8cb483eb2fb46178c491986319465e8c7b051e1edc3928f212245073619d81cd04fa0a1c7ba41cda1c209ec7c9401b8036073414082831f2507367bf828521f5006e83b90a9050e3d9a008c087101a006c008926701ea03e4059817b039a1c0c36d86dd03ea1dc420187ab06723f94572800f266207de212810883eb1b3c8f28e5f18122ee45c58bbf213e1edc2ba41cd8d621b9483a8d2d04da397c6048bb917922e2c5df909f0ada1edc1c381e12581072635d8caa836f1c341208c268037004493380f50fca05ec00d823506a60c1c3b88d2d0dd61b946558c97039206dc35d8c26836f06dc3cf83f48037203400880f501f2073407086db0dd6216c36e801b03ea3c5408441f5809a07d41ef91d30cae15743d441f58ac6073c99887a880371f043b3876f0f261fd403d803702124be41e9919923d6006c0fb81d2839b05ec00880f901ea203437286f520ea017c0fa87f90ff615c41b183ad03fa454423181cd006d0eb699a919909bd07d63c9803708c61b9c983919923d64cd40e981f503f90cee87d8f7f04fe430a166c34517c106de7b381b72141072662c9229184d063e3d4842b151e4cc2008c011010f1a740844011852600440c78087067603bc0bd880d0e061b3c36e8885039230245dc8bc917ee2e2c5df87b7070e1aec0f0909f0c1a0a3c17b8ff9059a3f8a0e4cc5903923cd41358459184d072613a873d03920904005907f0ede01cc8d484090f610dc683f80028677063c043880d0e0603f41538338831f0dc40c786f11a5907ee6218cab051e1452008c24b0d2600440078406831f0dc41d3834f101a1dc4696823504d6063c19d8885043e07ec0ff885107590cee07e82a7043e07ec0ff8365067611fc02243f5806a42a43af90b286e30d4c1fa86eb0de20e440bd80fd015e1b7436d880d0f8213ac2a985050ede175c0de836306e21ea401b81a3033607e42dc44eba676137e97c810887eb021c070829389460422070c80d0e061e743c886950d361fec3fc836d06de15ec2be82930be5026604c80930051021e04386e501c2064c696835281c308d41c886e50df2021c37a86fb01fa017c11a834f02f641d407083a38ac60422070c0e1006e074c666933b25f10d161a28c58810f05ec83a86e50dea1be495680871a5a017c786826d03162af4827904720a609e45f041c9971e037c60a4087810e07242ae81db0723027408441c982f6072432892fd0d99072637c8e710211021e0bd86f90dca161c37a90750f82021c09d839503ba15743d887b320964ae427580a509be08a4354858d0fee0dfa043d2ad02f641d404387fb072219443c281c8872334b43d9826d03960ce672f8be0810f4ab483a8397074e021c79a83390f6619440e44339822e14c40e58e5f18122ee45e48bf7177e2ffc2b687b70e4a0e2c2cf863a85ff4b6470e80fc84d304347d491e6842f03ac5764115a4ee2a9c28540d7811e15cc2b88219042e0db4072850b01ae04520bdc17b1b0209a2177c3a30f720a3c36c80df10420bfc1584269984e325c134881302f60e4482182ef193e02fc1c4881302f61cb42c784110d6204740f98863112e4c3c621410d8b8e0432177c17b1b0e2d9a134c81302f61d0411a83511ce23232105c20b10a505ee613817b18b108368ac84bc82f7204c0bd8383041a4a0c019818104d232b4621828f16ce329463981df07e90b561c1828f07e90836409817b041a0ce43f085cd06ca0d8c92a825f1e6a31cc6218cad17c20bbc652425f869e381a106c383102608343dc83390b664bec3648b270ec21c6412f85c91e6a31cc6218be1056a0a3c12090b484bf0ce42d988130d921d8438c87e106c60d9497d8b27093e08343dc838302f64dec64f8ba116ce310c5f08ca505aa16741d185cf051e0904254862d04be02cc235842d0a7e0aba316c2e509da22a219cc3830c7a327c64b8c73056a18b45b38be11e6a0ce2316c62d18e518f61c1817b00d2327c64b8b6707663f64431889717c209047408c42841b083465685cd8b66204c36487610e661f841b186cb042201ec72d8038841b204c0bd8cad058e327c5d08c97188631cc1cf85cd01be18b45b38fd910ba21a46ab820d194a05542a9876f0a0a06742fd836d06c6016c8c9462d926e445c8be86b1022e02cc1518be08c47094c920412f858a04bc8f144ed913a0aba1ddc69309d90ce6120816c813734e4234809b0fc505ee6138c590c5a188c1c183bb15fa31cc5b3811b0672327c019818126b232946568c9702f637d42cc43399026077c15a83410706190465687b9073a310c147881d035a22a464b863d0671190640981a508ae4b4c6218ca50ea205541cc85c5244a36e201ec80b0422115c132867b00790eee3168bc680b71b04362805b077614b231ec5b30d9247ca311cc2718b22bf46218be107060a3c120862d16ce046c5e3930b058e32b43dc862326a24d643588c97053a34742cc4623902632942e28afd18b22d9c08d8c2717c209041a2814d193e108c0788c970b661b243658761049a188a316cc2718b22f841208c4315fa0d141478383126e3ebc1bc86b10e32327c14e811f2531188e80d879f2041183606f8bbe8b43031c1ec459996ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c5d0829d09da224201ac25b055a1984145401198b22f84008800b02f601c46138c4319562e84120828f0f6e07841cf8081101a00d2042c7d1053900d6005849f0c4601c45d08c43006a0e9c13583bb01be3fac0758d390fbe1bac1538500806b002c0388f35006902061c186b10dca1be436386c3256a02148384071893e4b4c109832f03ea04949ad8623101a140201bc46923b20f5c21940358016127c311907b06a6038437591e507221402008cbe11006002c24f80110d62188c01a833d1e6a09ac6138c4320e60d0c6968241174234e437583bb01d615e201ac00b093e00443588623100605ec6138cab04821f2401a83a925a6085c109832f024a09949ad867b0db6026c01b8f68806b05ec65587b71886309c14783830482002c5d081e1073e42d415a803518e5011e172811703da0f845b34037a15a09fc8354035874e1f0424f817b1a5a0d0c2c08d39019e0c841ca8b2706fe0acc85a401182f632ac00580351006127c3db8387184e310c5d08241051e07841cf829d256a224415a889d18e60e9c06f92590d9e47843ef877b0ef215c42be805908d6188c0084035893e4b4c109832f03ea049414189b70c46083a008c0eb1fc5002e5f0800b001b1a74646400b83460034008817b18b2309c1c18c9700160cf479a82cd074a08d46218cad19564a3c8b18e07051e1ee41d086bb01d615c4159836503fe147a005c17b0022200c01a800b255a093434989ed0c32186c0e686df0e06128c0fe400b806a05ec0088c9718b2309c1c182411006003470280370d621aec66b8c4d07420a3c2748c83008e03bc07d800a808f05ec72f80471fca128c1b88703054e389a01bc0350022309c62c824120ee1b949239078806b004462c800d006a4ab412686190c36200c36f80810e0500d60bd8c97184e072401a8c2700e200dc040c4a3191900de01a8c27048200dc077800ba616002a038c2411c560e0c6218cad18e632140b84037848205ec40180030e06063c1078fe5054e422423c8fe2806b05ec613838304821ac483a8035069e08d464b8c4319560a3c14e8899112e20c44c4884d0e4a327c03f8b670236166201ac383048209b46218cad18e6321414782571bfe13a2006cbe1006a2c9437a800d002205ec62c8c270d3a090401b81fd20ed00d60db800d002205ec40187cd18b2309c120802b006e00d434980ef01f6002c0018fd70eee41fc3d88fe507fd00de1208383192e310c6568cab17422ebc14787b90d76078495a829d05a2225c6a5403582f600443e6800d006e128c37d804713da00d2023c1fd003500de0bd80110f9a003401b92ad13da068401a403782f600440068c590f9a309c1208e5f000609547f2907f033e389c83a8e00806b07f40e6402b9e6a011a006c01102f600ac040800d006a1a1c19e817b0f9a3164613838304820a344458c97188632ac449828f25c500360bd800d006b316401b8be0801b00ac07d817b1006003444280710e0641d497a400d82f6004419e804700561a4c07780fb18b21f34613824100161ddc27d8383060e03d40438a65192e310c6568cab17422ebc14787b90d76078495a8fe32152419c7d8803505720adc05080db0cce0032043c02b01f605ec0088c590f9a309c077833d008e0d3c40180f5191a024c0bd862b20ea1a4c120800b0eee153c3d4865104521d3c36686a9016210545e3402b810e00ac0dbcbe1034705ec62c8037984e09040db402b806e0954015819f82f600443e681a318b2200c38186cf184e325c6218cab070609045d7828f249a1aec9194037805600440cf8253049a186430d8293006d06de61381fb192d00de18f87a5006d067e5f0802b02f631640cf81b6834712446138c97188632b45d08baf0b9610bc19541a18022200c2518703034245bc12641a182f61f34107819f984e063e0e48c96808f316402387cc82e30a3c2744047984e0e0c142402b82f61bec83a802b1fca4bd40078109084a194c20983e28057011c0bd862b255a41d437d86f90022063c3e6834f046a05c464687770d6200ac2a7842908561ea4329822903361d3c05284e70f8a068c29081a082e3011c1a782350df605c4646817b0d62067c0bd9075095a10a20b8cc8d02f6011c1a782350d6205c40cfc559033d09f61b28c5e833f316465591b7194905c6023834f046a1bec215865302e20f8c02881a082e305ec37d842b0ca61b3435387c5008e004437c92ad031e0d3c11a86b10f9a00ac2ee92570341011e0bd862b255a41d437d86f90d6200441a9826d031e1f34015804702e2042497c8f150a32148432982290e9e136c052417182f605c2023c353050e04242a986b102f6004437c92ad20ea09b40c787cd00560eac31586fb1e2a194c36687c50d52074c02383e3033e04ec13e428782f6004437c92ad20ea09b40c783530df605c2142cc27188632b462c8ba118e62ebc14781e109d1063e2808be082e3177431590750efe1ac43e6802b021218ac83a8f150ac6194c0c787a90d9a08a427387c503450046008821302e10a0e0e6801b1a1e1864126427d872a0dfa13dc0ad1755084e0778aec82e3004409281f5065e0b9c969817126b605ec109827b26b605ec05591eb084a07f2109c1cd17c107d637286f904c905c600892d3065e0b241738217075207943e0817b064e1e4c1a981a50a3a) (ReplayFast.packedGroup 6 0x8c0c7823b18560d441248caf0e8239c4648424999520d5c65184a90b2e077c98487b70492124424f8c9b017e10bc35d908084930d44648823d813a158c34e92f903b247ac3d840238476063c98481a3047a008c1ab88030b2e077c1a886d904921d046c08e7118d6322424e842f190d092636c880507421ee42cb81df02d215dc63a84b3095214cc24e828f0eb6479c4c98995132e208441688a308c2143c18884810561008e11e823b031e4c241ab859703461b640af8993133224441248c6f183612a4299828f262617c423980228493057c4cb88a3132a20b436c875b038e308c25e8bdc838f165c0ef84a90a66071c160423d831e0d4411e8803100a329c3a08e71191508f60af899711461b640c781a318e2309425e8bde8477068c06b8b5501ae063c5b28b6b0db2479c4cb88a301ae09220e3c1c70a1d043e49c893b131e260c374810f18d907f62998c88832f07f40cb41af89ea49320cbc1af154a2c0411e81af154a21242fc8af70bbe048c2118b0115b20ca46c38196835f04642fc81af1b0214220d7c1191b0204642fc8b690b2a04642fc8b6b093e093c0d78b6302be264c4c18b5f033e0e2c59c41af8bf22d9429b8b6b0b8212a411d8b55074a0d340af8999122217c459c828f02be265c4518995105a1b641d085c1249a008c12a8479035e38f2127c1190bf22dac2fc845d16aa1b640af89971146092659c84bd165508f66c3845483fb077c2cb81fd100608a43a6872d082216cc358800102322bdc9848afb16022be425487b915b208c605f8493049d08a6112853883fb165c2ef85bf03fa08a4580815f133224446c0881300022bdc3a68493084617c2107c42f041d08a66c0810483fb16fc2cb822516021b640af8993132e2664417891103fa000457b8afb092610bc2f8820fa62613f424441fd844a2bfc5808ad9093e0e342cb815f1326260c3e987d5133224444cb88a310be266c36c83a10f6e16fc0ef828f119a07f457a819f15f22b1c36c83a1097a4964575847308ba4c4c2548afa83fb1c1c35a828f0c7e1ac41c685970bbe17c40fe8af90846132422e81f315d602ec05a82bb046107f624f8ac70b5a12f45758135035216820fdc983033d026e0d2809a83db0f840d5805103ea110a0e6c3b9101a17340e4c395016106c625181b0836f03940718d2900ca0c4c285409b893e0ea428e808b101a41cc0db86dd0db6187434d86c708ae4b4c8f5821704260d4c081809b0aca1eca0dbc49f01161a6c3a186c707ae188c32e41b1813a359a096c3a90bb604b20d1c3a5057e0d2c70340d3847a034a096caed25a638c4071812d011e022c1a88248826b05f409a41a18362145c5bc419f8ab2105a0cbc5c1155a048c1c78849078a4a3466a86271625063e2a9818e81af45ac96380cb018a035a0c7c115027a04540ba809703a505c63ad86e91f5211820a4c533065103ee2fb9177066103be3a38ede81c316cc39640b183ca1f041d4826508ae2bb413d92d2806b168c3db8383017e00d4942898113162074418929e81430e7c8a7407780ee1eaa049c4a31e29021e0ed91dd0f65020625192f880e30ad41cc82dc808f052409780c6806b1aec05f8ef12509006e24f9242802f3a8414e4011a4ce11b2006c8550e4a048436b400b80064ab40cb400598b20044005849f02f600346138c43195a32ac5f08241000a006c01a83a500562bf400b85710b5a086464f818505d2329200bc00b093e00346138c43002232b40bd8cab17c20904002801b006a00ac57e801716ce046c2d183a5051e0e0c0af86d90b96264c011885f01aa07cc7329155016615f42924035800a05ec655800d00163cd463982b5006a327c17c8f6d15fa0ee45b3403598862f8463982571e6a002c24f8c270482004465680050036188c006803515fa0d4c220905d194a4b842ec84af0a8a131c2944035856a1ee414783a1070605ec65583b916ce077c2d1881d0aba260420b8c8c800b309c5f08241002232b43dc8c43051e0e841c1817b1956299400681e50016127c03886230006011c1d2802b15fa005c1a2839516ce077c2d1811b000a1f2435a86b905ca42d445488af05720adc44e888f112e00d474084d9017602d42508259055500160ef8005053a4ad4812889905660534418837f0b5a07cc5c38d14808f0e845f08f3518e6011c15a84e911520b7c3e48e2a80e300440bd8c2717c209046568c43051e0e0c655800d00161ac437a829d1122225c4c4804700ee02040388c9e81031c9467b407182f6200c655807f16ce168c3eb87190f521564646404797c23cd46398257008d01ae1fe806a802f0e9400b4047856a106200bc0cf00fe0c6c1f08d390192014410c801722a900ae8b1928f01d634e2006c011184e310c6568ba1051e0034181401b8dca1be495686d9217500365d081e1002232b43dc8c2718860a3c1d08be1048205ec655800b093e200c0158047067a0b3457e8347194a0eec0388623001a1f2c3e4833d03c21ee414783a10706037c36c82af07e60bdc44f88a5059e224c139886f0536106c05981550a0e140c23481d103b2134c2718c9e801b003400d4071867a0e0c35886f500ee0a7495a87b1112e0b442ae898919ee327a023c17b00222e846568c2718862f841208cab001601c43e4828f07060abc44f88931156011c14d4071851e)) (q (ReplayFast.packedGroup 6 0x32c0628351101a3bd490b8be30367042c0a4c09104b5021e07d822104060d5c1a88b63101a071c5b285331efa04242b1809d0d3a021c9ae40fb8542088c15385f9109203ec56c8af715fe0004087d2db065103ee15388490bf20a840a483730366043c6118c93194231bc07d8c9c821f0a9c150814903660dcc96380b30bf2170c15882b70556043c29981710be2124c63642ab8556325215bcc1b02e23092158cc7502e2329a155c4470bed052642485f9195e30ac64d8ca30366052465442a78542088410185df178e2dac1a882a70212098e24f85df178e158c04e869d04c6359c7be8fe501550a9e10185df178e08845bd84871302263c38887510212158c04e84a30d3a339c29e81da854306ec16582a106be053a150c2210406177c5e38b6b06ae2d8c150817109962d520b8c16102e10a8611085df04062f1c1868b648537308c2998c2483af128c0eb4293992a14cc6494281850215fc7c0428185023d1483d428185021504857428389c20a0a146c4e516ad01be0378af685172ae42998aba848f1a7412341658d360592143caef15ae4a14579410787362baa056c0ad020d01de37a8076850b165c2c98aa885070304271830084ff0f3424c842084f7153c1e8426b81ea02da12ed0c119dd096e1768975081d040e03e8102829f03840cb8023029e16f42ef8f71006e212412d825d03c22bdc57c8aff095209ac22a8b0101362bac0b082eb014109ae0a785df006e097457b863309f6177c01b8af7101a026c0c58aeb02c20424251849320ad09760a78ab284b7361c7b8414f8446177c01b814e84a316542cb8aac82ff0a3c942838b0d7605fa127c3a1041a0bca0b2c6950dd61bd4813803882c71a5402c40e1832e008c0708163173e32540b281e1073e0d441108b65071e361c09c92c7194e309405987b7051e0e2c35d817f109a1c6485e8933047e0acc348417f9302262440e8897056634841504165800e2bea0b1c0e1032e008c000855304920c340b185890366088428441638002154c124824f02c60594110856916d505960d9800082c700042a9824902c60c345d18ba5036605945918b9d03be164c249842f02be08cc4c98983041212fc1fb40dd871a02fc35d928501ba26220b2c3510e8e05940a0869d013a128c0bf8ce70a464c1a127c00103662dea070c24f01c209420ebc69d0ac6027497c87b123d6075a128c2210bf22d92070c24f0046177c128880301c208842fc8037038e142212cc28f2541094612781970046177c6c082210bf200dc5b483470aa62d541248b6b26ca0e2c0f0815f1326265c4cc88a310de0bba127c023049e2e7c40180e10b12177c0e38036849f008c5cf8023032e177c2fc80370aa60d1c12493650bbe2e945ca815f0db2265c45184bd01110926679880d0ede067402f86db04a200e434d87a88477041457d4197986a06260c4802306a208ec0cb8b910442311c5a28b1103660d646088c3d188203ec61c423b84761edc2ca8b9104422d1423792c7162206cc61f80b3182230f4620853309521aec19485ef04b908ee5c88221188a3b545a242318d3a02020e3c351033a071c02f86db04a1071e2a9840a8367154c1bb419797220884622835f1689062656f802301a7088c5c8409b901a09ac0c440378bf22f1a011c023006e30d40c780d7168a31040ef85970b7a04b462387b90136200c4028357188a30fc6c08411095230f460886b10461026e0d18c39031e310406b8b45025a311c3ad85bd06a21ba44ca882d038e30fc0a0855d078630ea047c6e90eb6265441681c6806f023c0118c35006e2b7a047c023186a2b7c08c85f9008b08945a240238136011401192d315da038c04780970bb60ea471883ef0206022c34d808118a1026e01180d3008a177c04d40d395ce001c629404580463064011804518ba034c40186130476314c0cb8c570b82124c21786d9051e0e849618bc101aa4a3c0d94197804649dc06a86d906fa3ecc0cb423b8fc21b641b2836324aa2f0412f8c57036713c462740d3808a008c62e80d318310636238927681a7008c0698b4f0712077c14783a10b821ee436c87f113262084159818d189e06ae1d2825e831b0e842e086d90fe2265c451818c832f4c2c627818d897a2f02069c5c1083e0ee462b8c530b26124c0af8233132614cc4c18c550bee4a0c62d404580462b9c08c8045031a184a022c02315ce04640228c5c80a301fc1fe8133042a378c07e4045893e2b9c0af80d31326260c1128b4f078a4bec1f080cf0b6a0d8c1c08c5b0b2a1f543588d39088606cc10c80510089034e573815f1326260c069818da5f6044a069cae724d6316c2ca87d50d62034c089c225169d034e1e283e1088601ac064836300a20022011c023025a034a081c29516a22002069c02325a6055457680d50752176c718803715b2069404590730a3a203457d874515d6116c0c686cf08ae06ac0898751158e12f445088a5105a23c4230837d15f22bdc2d683d709ed00de0d280d3028e0ea42ed8e310bbe022c839851d093e187430c861b0d361b1c4a68b51042e084c23480370206196c21185651ec608945954023832e063c984823b03be165c0118ca90492200c4098caf049e0f1c64d8ca3092610bc25485330be2082449d424f831e0d4424f8c91013a158c34e826325f24c0c0558be48493) (q (ReplayFast.packedGroup 6 0x15f40718047025e00440148065012e0152038c3b9001a15740118071188a127c0818caf194e00fe01f8c748207495493b836d036d00fe614803f16d101c69ac800c809f12bc182403f83be0b52006c03f25a605ac576850b012e0fbc081800d01161a6c0408c88801b003401f804907de342c1dc8023009e0ea42ed8e3125a605ac576850b00260e0409b8097194e21543928987115a01c40ed85310ac6159c6594071867a3094638929517bd013e29985bd001a00fc969816b15da142c04b83ef0206008c2c883b902aa0354024808f009e124403888551302245413b846080e3359c65b404f89fe326201fc04f184600340278c3f007e328c63786d9049e2f72027c00d007e107c2df83b900e230942c88533009e02c66158627184101c60068071016200fc20f8ca918e2441c1278bde8163107c62040718b22003401f85bf0772021c2998071016231dc3138c6c816314cc2c885bf077202c40a786e9132626644c189110be2124c2d4414f99360ca465740b1895214cc2c885bf0772445c8be8117016602c4374899304e60eda058cc9b092615542f84071801a00fc61c800d0772311c30b8c3c809f305c6098617181d00fe8b181a9074a0d3c2b88e0706ca0b14170402b874a00aa006c00d21b6013c57683ef01c600fc0388c9325a605ac68580b0827f0a3c1cc80348163008c1c281df25a6055457680d50bb61f040f28087184630fc63780bf051e0ad41cc80351942202c10880b104ca115c21b86cf0ea24af41be858d11ee23e43ec885f236222dc0f98f3d05b20c62038c071007f013c57680d507de003486d813f007e32540118c251fb2263442e8ca711ea0df440589d0807f4b4c576815501aa16f40478d0b25a6008c0908533095200fc0ef815518da308461e8c99056a0e6440484570ea2118448b91b11b9e0704782413f809e0fbc00690db16ca16fc969815515da03545b0808f8a66124c21785f1127223d448a848d1ab61182027c00d009e023c6518c93193a49dc06a855b187d023e047804f001a328c64981df010e31546118c3f0ab60b5406a928f18dd023e0278071801a2ddc59f808716a6124c5b7869d013a128c049825300060904598404f801a436c0278071011e04fc947930b01aa32542ad8c40827f008c0ef813f029e30940c68c10829f17242e081df1fb22174433898f0fde0bcc3a885c10f72441c20e84a7033104fe6368c2102ba30f2047c071010e326c6548c2b18ba4c2c93b92551fb231dc06a8397188e217444e825917c901c603880230f7214cc2de813f011e08cc1d283a100461ee40ef815f0926264c61091b10566097a047c5330b7a08cc2de8493011e31b209fcc3d01e23042038c4a90a6616f427d81df010e326c6158c5d1fb22634090885d10c2217c657890d127605fc2f8843b1922241c2b188131e09013e00690db009e4a3c98580d500e22e0c5bc855b169501c694780d522c616ec0b980230a66053c0c8813f00e2124c5a4413f8f7214cc18385f109fe24e41608753046623d45a48b4d0c1610bc18a8813027e37e20a7cb7f092610bc2f8893911ea05dc1f281b116e9013e00690db0312021c0118b6b009e14c42f5814f03562cf40c68b40835717245b086d902be156c4cb80d5114649dc0d7414f96962d1c0ba809d0946053c0e98b6d0005013e2df804f16ae189c5a1404f8b7e013a0c8cb3d0c4e2cd2027c1c50b9217c449c893b131e260c3f78b6104661d440278b4b02ea39042a98813265e08b20c4c5330b7a2dac3088999122207142f8415d878206d2063c395101a02c2015c17303b2381c04b82c50a4d003604381cd0056008c1f88191001a031c0ae8c2300e2328a0aed30b024206246578ca9008314cc02040c783be008c0638ca302ba06d2063c02307e2077c0d580c703be008c0af899313060f0442a8c74835732bc63b8c2b0f6e21541cc82b505ad00360118c45187e21544c388ad02421c946088bbb04820034171833f056606ac61c41918056008c0438b6316d22d1442a8981039a263c0af8b6a831301c4063c1ef185101c614784508057031c2e6849f0d9200ac038417f9946426465440718d92127c2df80230b660624038817f0322306c612808f184506460ef815f1326217c1e08c7102ba3f4425480b3092e4c4a038cca318ee01c40bf8ca880e3021c2998c2b051e04841c281df00362f9419f824100e2382471c87a51c4506262df8c47187230fc0478c4102ff49541b18d7882bb308c1e08c6e818f17340ae91630352127c3648d39018e0b140d5415d96722d545b58b450db2093c595414f966a09045944087810e0526165814e810f0d5c043858f22d61822043c2cb029e021c0a0c2cb0045021e043810f84b60422043c109010e0b2c07085df26ce0274087834b094605045ce85630996359c13181d917460f945bd8155250a46340ae4141828210c2087c4a3013a0b2c07084fb0ac60d446b381db0322076207dc5490dd1032e49c893b131e260c3748286810f088411182a1010e2b645528aff0bf22124000810f15ed021e1a881c70f6e021c96380b3027217e41c780fb03c20b2c0d98373019603144068189242e0e7c75e817f021605245ed425b86a20fa20d9c351010e4b1c09c838f01f60dcc06580c5101a485c5d881b31d79071e04392c702720e3c07d82a106e6) (ReplayFast.packedGroup 6 0x340058b9b005a05840b88c9b101230f441c80a10e32394c43540d18892234204ac5850aa60764084911702564c5c2a880950b4d013609d8547129225dc02680c50bc6161419240b1a22e45f411c8091010b018c34a8093021101e61a781d4805f0274251869d01024cec07e4029a22e04ac8be85b70f7e078c49b80630bba049c31284b8801700b497d858b25d200341e2836307c2045c043800b183230a461188551302263c608815f185600a41de807906160a6a005c085005a4bec2c592e9078a0d9c1b183e10256045c06880cf001a021c24f802f0036035405880dd001617ac01483bd00f230fc5ee828f02120c0c04e8137194501e63928855243a135a014c0cf01a20f8409583c506ce127c01785b50886119c21a8029012201e437a81f680171edc0f0802d0b7e0f141c0836306ca033c2c58087025213fc00588550a6609044c08bbb213e2f7c147937b103a0ad45e540dda5d216fc62a819717820e7c147830318ba037407685eb0212027409bc80d1ace158c7f2856e81db17c4299830b18ad037649c889d04b249647368c4e8163021c016801b093e021497d80cf001a316c6228be3051e0904181800b01ba32ba042c02d25f6162c974800d078a0e041f08117019e07ac0c9808717262e341138b9d174621cc39288552322261c4c4890d112e02c45c8828f170a09040058e81010a17ac07640dd8bd6057408440b189320422017c1f107f203f2016c02f026e00b406a800d010e177c9b3805504422dec05f80b1029e2e9406e8b90829f003401680d5026e08840178b7b0ab62e42058c0b110ba23d430583e503620422017c00d0b7e00bc006849f026e088404380550bbe4d9c2cb8b9d0242053c5d188550e4a261c4868f7d00ca006c1d182410bd6429c85284d702121e541de809d0855053e00681370442053c2e68ba4829f177c0069367026e08845c8828f07f600b209bc137029e2d840068b230b86078459c802d01aa20340ba8b69090e260447a87b70b2610bc194860b06fa241c36784fd00be013a0bac137101a00345918b39010e2d3c01682c7168a2d5414783831efa4b6412b8e6702e504de09b8b6a82e70ad419f91ce829f053c5af85eb026e2dac59c800d010e2d3c7be801b048205764068563214d053e0438103169d04de59c8b45051e00341818b2281bb060406e8ba2805b00340168087027e027425185df26ce01545bd80fd092604da09fc00d021100be0178108826f3df49339354825f3f947b140e39672038c5a740c789de1b5436984ce805b0034043802d0bd6031a016c087001a01542ef9367025e031c00d8f7d0482429c7ef86ef08fa00b2097c00d074504a66118bdd0482002a081cb39093e038e00d93551655031e24f806481632c8c7e88b9c80cb01542ef936724864d547be4055972608845a7404f973e08845b240359f460b6c7e040119026126a006c011001a0fac0438181018d0046032803500aa0044006804f07d615740158c7d183a11945ac406580ca015401a8011001a15740158c6d08ca306a032c055006a004400687c707d615740158b5d051a26044c78610806b0034027801100aa019401183eb0162038c612839d03be008c64a8035051e3102071c1df1866334409f8c4a81632d040d08b4a80e310bc19640658046015403286e91326260c15a839d01c64a1400683eb002201c44cb882f0b2a30442de80b081c701543db8023001a0fac008898300e2077c61091b1187901c63e3848716c101960118055002200341f58b6b03be30ac64d813f188d013e93b80e501c601940ba8547064a013a02ac00d0aba0154015807118ea00cc6384071801a157401580551836004402a8071020616f4006855d005631b405f8c39074231d410393510ea21ac425587ee820700342ae802b07d62d52038c055001a15740158c7680ab00342ae805500e230a40948c2480e3015403885c100460e74006855d025e077c08183c113261fbc3a88f5d0aba081c65341038aba310492a84af009e11d40818c44825f0154006855d07d62da45b28129a4aa12bc027847502070d8c8214071801a01546548033195d0156008800d07d616f402a80710dd2264c4cb882f02062ce42cb8c21016302c436c84930b7a083a081c0710dd2264c3dc800d07d6015401182b5073215748d881df16d2204c78085eb16be128c7754071985600341f5805500460ad41cc801107060a3c03881df0b2e326c65780bf0e7e204c9a886b1128623a4479881d10ce226c7ee8f3c80e30fac5b540559822311c00886e9132623ac0068b45187a311405f80478c0a4d42015c34f00550046043800d00221574023805518e2040c1dc8087001a008c00880710f6e011c2ae80551952309415a83a116ca077c1224103801a157402a80471881015602784990205011e043800d002201c401183b9008e01540948c6b005f157404e802e8253127c1d083870b2a1edc21c82b50eb61ba44c98995130622dc3ea87d3033e1c8c38e812f1676077c094882105221afc4af84c304c20c5c19f8bb0825f1ba44c983c103be2d7a02ac047001a021c011801100e2127c61c83870b2a1ba44c98983033e30ea023c00d010e00440388023188e011c24f8c7703be0e1c2ca87b7056a0e64615828f103a26040cf8c90808f0ee45b540118b5a458c94781a902e6)))) (q (q (ReplayFast.packedGroup 6 0x39603f809904562bd204cc07f029213ec401802301ca1474045907325a6115c57686cf0d3625340aa845b0ea2035427d85df0846023c2518353049617bc13a8be31cf209d44848ac702322f7203fc4fb100601fc28e85db07524b4c22b83eb15da1b3c36e8e3102aa05ac3a880d502a200bc047c08f123620bc1be8c86811f1184644407f821e17bc2f6819309f6042404e84a30ac608c434e80dd224e3e1c98182531ec6210201bc56b091100360068019006e014e0088223009617e45c9404b80163dc201bc02300330064008804b03da033c006807f05d2127c27d800b04460f845ce880d006e062c0ac8b9506824c9c82a404b803201fc00587c70596203401e401980fe0e1c00682e90022127c27d85df0446012c1f083c506d6023c5ce813300a600645cc8099091d023e00883c506c6033c2ca849f001601446118ca3187e0e840af86d91326265c4c188a30faa1ac492c8d3913c501461e2836307c2033c028404b801a089403f838705d21654008849f00162dac5b1804b168901fe006801100fe023c07e81ed025f088c5d140fd81fa003203fc00d0a6e004424f822301fa4bec1f083c5195e2e8c08b838118523114220828f18ea01fc0af92e91942264c254889304e613441de8be3063609048ca40fd844a004400580a585962da49ac8813167205345b1801b09822caa04fd2fb0021023e2e68010806f203469683430ee2112c36d8d39014a11ec02c400d801a004400585df004600dc573400d8596004424f800b001a1734406803d019e0f140f6838115b22bfc56f87b7051e2acc563817315d601be69683430dca34e201ec1c91ee10036008800d093e002c01e8adf1602002c56c828f06062aca029c5b5019e078c0298133086a04bc23382f10bba101201ec011078a0d9c1b183e1022e033c2de84fb001600f4020806f03e2085407e81670086027a037c0d507fa2b6c571844d163100f697d8afe801b002c27d803d15fe0fc41288011093e2b7c552800d16022be4025c15f132607ec152403d8596004424f800b0d9216cc9ac8d7910261d8456c92db06ce006c56387330482059485387030f3e0a0444284f88023002c008813b00f22bdc56f8ad9007a2bfc037898110d223d42e1849301be10bc1949239014100f6005801100f22b7c01e82030bbe2f1c09d814915ce2b641478383073e2bdc0f0800122fa0e4c2db8057101602cc8c9818b15d61ac40b082b5128637ec024c8cf06c100f600580791602002c008807915ee15a456f40118022002c03c8177007a06240cc800b000201e457692d300920cbc06a81550ea24b6c0258b0f161a2c4c230918d10a9012e03c85bf0322000403c85bf0152023c58e403d801601e40bb8011000200f4054804b156e0a2c5578abf175a189a025c00b00f200042ef804b15be2bdc57d84230b7a002c03c80a90322189c58f404b801601e405480870002177c1a4917d222e4c5c025822f018a03d42ab821d15860d4c72f85bf031a1374560823315a900f6005807902ee0044559808700f2002c01e85310bd60ebc0bf84a30197000c56c8241158d00f6005807900fe0de409d8af715fe124c2de807901a217c498880cb15b9004600580790002004496d8af71ee22b64563817715be0a3c120851515fe00f440581f5042e0b9c0c391350a1a03041bd403d801601e40cd8ade8023002c03c8af71ee205dc56f8ad9051e2b1c120851515fe00440fa803c8023002c03c8adf010e066c0ba85310e7e204c008869d0b55066e03c800115f616f4082818704662c020ccc00b1565023e0478b168323124c27f931115b5063603c81868313002c03c8001156603962d887c125a601fc57685db07522a64072840d082a216c28e417f80f22bd20bbc14900462ac20bac00b05490576406815c82e302746a4415d9ce2027406e819b03ad053e2e48c47073231da0a3c76f0aa6181c02f40fb8eb603ea09fc69d04f504ee000823a826f16b41ec412f8b5a1682094c5af0669026e0d3809a824f167472741198b36114a054c0a904690416036828481c31da429640d18c4208d2049c2cb01c102160c9811880f3064c08240078872001a036c193028d01361c381b8805b15c430f402183ce0082006c1210081002e006806d171a170c0438c19001630840168085185201e40268c2310aa26044c488f511de042404e84a30d3a359c04983e5077a124c21780d1091501e6036800d171a021c60c802d184a04fc04e84a30d3a359c04982531762020414d813b00f20efc60d932f067a0ad47f08501101a30aa076c09d01bb1a74049406d80da164c00680dd250a1aec4c488ef0212027434e8093077a0ca42f591f081bb0214036808718b604fc04e84a30d3a024c129849326aa2f8a040c09d0d3a02042b1812e812b027434e809304a602042b18c57178214cc0974085805a445c8be82390122002c94192f7001a0212036c087001600345cd802d012a01b406e834718d9037602681e10736314c15a8c990f6e0e0c2d48981103a0a3c61e406d8016025464c802d001a2e6c2e1808718a6325406e8c6d00f20d3c6498293008213fc08b83bf00d90376005809519321edc0438c53070600345cd82b517b60cfc9538c3c812b00b488b917d04720244062811700164a0c98b800d00d231b404a800b19264bbc64a82930952) (q (ReplayFast.packedGroup 6 0x117a010c7c1100601b42a985d70ede067402f85050db60d8c57880950bf614a4262802103fe12d4059803902a21a6c04887a91ec61c645f18bb100e22f6a04ac50506c6175c0b7817902a207fc0fc8573037e05740a3406d973e31046538c2517be07841c3806c811f00ac0498803087a0734839826515da1b3c06a8c710bde17946208c95184a0a3c1cc8eaa80db090414787b707320ad419f92b50f9242d202bcb4504422e42026cba504422daa01ac39f0a2100c615a833f02d900ae01881490062200c01583510e8239c40a08108806300ac04793510df600c4026802b011e4d64036805716021ee49a886b1009a01b45528af715b202fc0ef8ae71006410c1c081050e7e16bc2de85ef085e250c84088f3094e219c0f9811709e613dc2ac812904a600d4001408f8056023c2518031009a053440185ef00ba36c404a86cb00aa09340718225019502562de806d15ee2a945738af901e22b62047c031009a0a9202ec0e700fe044a018c02b011e157425b809509461a7404e92f9075e4cbc2f685ef1f0e3d8c8689127000600c402e8bbb179609848de4095811e1574401802b0b5e13ec02b84b7040e4d649a8873f1ad212c42a683af0d8215ec36287bf20860da42c180e90d2a41a4051804d06c6177c2f685ef0df6064c88d90d1224e000c13c821b0112070c7c3408f900600ac05885b30d921d8424f804d09f61b2c126808f01ee1a7404e856301ba4be43818533012a2d44090927d0bde40f207bc6090b7a07f464484a903be1c642f7805502421254484891310ce3f44059846908d6421c2168db1120d023e0478b5e81bb128c62a8c2317ba09049b88080811f2d8c0478b2a816302c4251869d013a3c548e383bd009a18242f6808100aa2cac5ed8bb117ba12a407b40b18162015c06e8c8880ab008c02a40f7824203dc7ec40dd8b7a321c60f8c5119221ee407840b1809a2d7a015c057009a14240158228811708fc8b38fa7053900ae02b804d0a1200ac01fc2210b1100ae02b802b02820392015c14100ae1854309808b00ae15740158613009a14242bb80bf07e2077c0248caf007e3112024c14f0f6e201435d8c77188e250c15a828f0091022e02b8615009a14242de8169095215dc0ef898d1fb232bc43387b9083901fe08d811f16c5015e02b804d0202015c026807f01621f1c3f285bd09f6200c0dd85cd0302201c0368af7029a26744d58ab315f205dc56c808d0116048407886350d361eec3de8dbb1b52199426a40b180ae01344018149007902a60118b9280ff200c5528b2300da17340a481c880af015c0dd85cd03020b1c03f81e10406013486d85bd0bbe17b42f7822108024d9402a80a9168a2d8c5aa842f051e0e0c2518563073212a415a8ed712b1023e2998080811b0a5422b407f8fca015c3e38807134220fc16381810b9a064c40185ed0bde01fc251869d013a158c1188f151f0e4cbc8e38f63011901fe5cc845704ca2bb496987510d9e03540aa808e80af01fc02b849f009a200c2f78221015208f41a880e280af200c026807f00ae127c02688030bde01941a8823d173101fe026807f01ba02c2088c2411795041e59c8b4f04822caa06ec35703ba07841019365044201545a28b6916aa0ad41cf87b702c246c443580a0816301fc101804d0bbe17b405884a30d3a02742b1842b238e020404440b180fe02a6101810880ff200c026805700fe045c058834f015102c60268b7d01620d5c3178b9316462e6c5d18b91172a2e340ef80bf0f6e0ad41cc828f10ca07ca058c04d100601bc5c9835101532c8c5cd8ba3171a0dd438c8e71173101fe401804d00ae02a45c9807f03ba01ba054c803009a015c1a883bf173101fe3178b9316462e6c5d18b91172a2e340ef80bf0f6e0ad41cc86bb258101be5918b9b17462e744c68b8c80af008c16581c880534a0c014404d809a015c4018427010a01bc88b811722fa02cc89e86b110721c6427d85df15ee164c1bc8af908460442037c04d2506015c27d85df0052013488b812b262e149c0118803084e4a0c8be82390122045c059883907260f5489e86b10e32037463592ef00de30841518bda80df07f40888c8880af01341bc804d1006054c213806f00ae01fc115810703c213ec0c580a9029216f457c8ae715be2b6457b8aeb09520e0c14785ef085e058415a810912b2128c6ef407f809a200c213815300de08ac559406f809a200c21392f702a602c2026c06f009a01fc07ec14901cb184c2bb849f0bbe006c3e682410bde000a068c0d1195e31141e08c7481a31edc4028c47236a31da03fc06f009a021429c406f809a177c037825b09461a7404e8f1504a61f342f6808080df060c026c07f093e033c03780d100fe03940f680fd009901ce34e849f019e123c1e685590efa09fc03985e12349043e56f8ae7236a2b6207ec69d0292127c40183c506c6006c1a98dd30bde088c13a8ac6809b13ec0c5814915662e8c5c98b91171a2e5429b81590b2a0a3c1cc8341009a2e742ac835320a10396068807f03da45ec5cc40d180fe07b406784fb10060f141b18099005e042204cc76d1cb501fe03f809904562acc068814910062b7c57f8ae715ee1edc072869d03c216f406f842f01fa2bac696877108961b3c36d837d039e23dc9028af881fb037c1cf81e1056a355c43591b115b1) (ReplayFast.packedGroup 6 0x1a6000800680cf260c449838b0fae358c14e40658b8a172c01e843d0021018e374801080bf318c2fe405d80320e84008405b828a0a5a02bc4bd0fce0fb202ac31d0021014e020801104d200fa028c389253a0a7a027c01904ae0102026c7670e6e33ac16187ab06c60972025c6d904d10006000817a8093000411a404780020eca022c001043d010e0008f0c80830004639403f8002327a01ec001194900de0008ba08067000457e403180022992017c001192d00ae0008c8c80530004613402580022f82011c00116cd006e0008bfe803300046214011800232b2003c007191d00366a281f2801717143f98995132e20b441780370a1d002600084771955001e0009251195500160028001800e009411281eb029200047b8800d03be006456f8b0115f60e843dc930b02be2bac0878992800f00245a280070f8e002401285df178e00f45a783f10002004400c8b6b154a00345b2930b16aa0d0415a82f916c6057c4c988ab00620a92004c025000e000400580230022006c014800d093e00bc064800905f207bc61c930b18810026000800d00220f141b183e1193a0024021813f191100a600d80010022002c0118025000e00340158ade80370004008800b004600940038019160200a4654806b2616328c17c8032801700940a480010016014c573400b80020094008803f00360094005800103de001a00dc01b00e6042201fc0d315bd006e57c82231739002e00c8ba504462c02003c03f000e00040058011154a00f40528b4e800f001c2e080010016004400683c50036329c1b18c290bb2311414783fb22a900fe00c8caf0032001c5b5403d8002021a019c01918ed00c62a1919b1dc500be035805080572bec0af806b1326099c57c40298002003200cc001010e0062010c80d01b1006600c80230002002c00c8b9304462b9a00cc00105960064010819300f220342e6803c804300040108025001a069457d40258002002a010c0190002012a00cc019034a006400080110016177c036836306150066000801103da0084137800100160064406805e80430004008800b000e0f8408b801b0042088c5cf8041173900860008af900822bea00dc12f15fd001e000809e8007037c14b4001803600a440180030002177c01080070fc200945e383650eee06146d7827d0f3e0c8a003c021000e14240018007045100a600d80030002001c401802900ce2b7c21380448053000c2ef8021178e008400388030056024c00d80030002008c01480330fc200940a683631e5a08141a9802f15d6306c5e5807f0c6100be0a6849f0bde0174081902f044a095c56340298c6e14e2010c0070036000c0008803084e03f2001c803000e006c1a38021005200ac04980030fc20d8c92a80648007200c003801b068e0084014802b01260154001880300360d1c00380210052015c001880300360d1c003802100524d94401800700360d1c01080290aa6053c6cd802f172a08845aa402f87060a3c2f6804d1efa095c19f8e4d09d1000e401800700360d1c01080290066053c2a9802b0126008c92a83631b36472c0018c11187a2d145dd8c39187e0e0c1208030800749dc06a8003167230ac60d8c2117621b6415a842f04ae0cfc1be88f711f24c4c45b84a70c060c5a001c28f0706000c5b08c9b18da2f6c0ef87b90db2448a001c5ed0bde03cc0018111051e3b5c868800304ae041c0d68bdc80531efc0f1841f072620e489e917d222e0eac1054021800e00ac04980e5000e15dc00d83470c2a008428481df017e00fc0a7802b0126184c068889f0706019c2ef927701aa01243e6829718e9008600386150aee001c00d841f0b12200c053806701be0e7c0f0802b0126184c068889f11ee0df436c8c77052e2f9200dc02b000e200c2278021084e006c31c8afa803700ac0498021093e006c0158c57184a2f7c12080030bd202046454021800e00ac0428afb089e177c0108029009d00860158007192a021457d802b000e113c4018493184a310465483a10f72024c62b9309220e10bc0108069096e4a3c5b28c9d01aa09c47ec40218126315c612838318820a3c63882b500422d940ef80bf035a207464e88e9008d008662b913d222e45f4358802e800f00ac401802100c6173402d8afb000e3252031c0211006177c0318001087a14141b1806d878a2f1a031c0210056200c02fcafb000e024c64a803d03da0802010c02b0126008402a80210056024c401805f00b6315a02fc021032e00ac04980a90b86078401588030bce316c62b87b70aa6175c3b7805f0a0a1b3c1b180df078a02546298529085e01c2010c02b1006023c0108063009e016e0ce850506da0d8c070805b0e2a0d52031c021011e00ac049806300cb127c2f7806480c700ac04780211006013c02f86cf0db606f403785df0442015c200936516c62da4392806c804300ac4018021227a0b1c031917d222e1ac40ce802f8166045c6128c7105462f7a010c08f0056200c01080ff089634b41a18771069e1b3c36d857b0ae215f41e48719005e2e7c6208ca7184a3254036c0df00d900be067849f07c200bc7fb406d876a2132010c08f0056200c01083c506c614140368c70804317bc2f285e70bda023c0158093100600846388c3918ea2e5463685530bae1dbc02f80950f6e07843678529085e037c038c37d094e))) (q (ReplayFast.packedGroup 6 0x1407a80b7013a025c2349161060100b62fc8004803f0064023930e802b005400e8013000a007c01f804508ba00940148019002201040af86d90419007e1ab803e802b004c0028015003e00b4000834d0042001c0148019007e008c00880710b460a3c3a381350352057c4c98983001a35f405980470d62127c09b402d804200a400c8037061e004200fc01f000900560028015003f212401f4015800a00540098005004a010401f803d009e0d5c021803302b603ec008801b901a0b9c0164015807e0d5c5e34013800a006c1ab8351006a004c03a83da802703040028803002a006c0098351009a04b41ab8067093e012c0288d73003e18643a2860f04da0c040e580ab0111007e1a8804d007201ec00f87b106da0d8c2b1805680a30dbc67d801f0e8a016401c86db0e05012e1a8869d0d36059429d931e806b021400d401386a20e3c588916b02724b1c12d83dd002615c477a80f901ea03141b6810b03a24c643f1807d0f1e00aa00dc01b006a00a200dc015003a019c401800500a2084c1738125065e0234016804b0056006c3c9828280a300fc022c00510922f1a01ac03509460022016c01d005900d60348067002a166c00e87b7100600940208019007a00cc254815b004e00dc016c213024a0cbc4a6808d009600ac3c980aa804f17140f080a101be00d4435886d1196228c2418296802b01a400087cd00ba019c03887b7000a013c0088029008200641478027002a0d44588802303be00b4022803d0b8e01ca022c005003200a4147818f006e173c039402d8032200c3a887e70eb60ab401e889f0aa614ac41087b106121bac8624015804e01a4022859b00e200043e6802900320a3c00b8067008200c4008804f00ba1edc0028043006600b43f387550eb2005415686b5113e228426c885f111a17e401181df023a20840f982bb017602d414c84a101060a22016c00500021f34033804f0022009c00c8029051e200c2fc8bc700ca01ca00ac00500021f34033804f002201140208043006601ac01e8cf3004e127c00c8029051e01a42cd805d00e2200c3a887e7055a227c4498983053e1f5c059871905fe00543d486eb02c64392013c01900ce00043e6804f00d2011402e8005004e00a40348019051e01142cd8803000a0d4401687191ce20022016c029005e1aec03f83e71d4d009e014802f0d76166c03887cd051e005c020803100221edc021803300d600f4028838f00aa00dc0ab88c5004e0af415d806d11220a7c05980bd017207fc0fc805b0ea20054016405b82ae173c02d87f301b6031a028c0290046011c08e8050808b00043e6806700d201c44018005009e00440148041003200fc147884906ae008c02180330b46011401780470d76014414f8195112201b644e88b3097a1f9c29740458e8e011403286d900de1d443ad803d0bb203bc2a28ee300f20bd2033c00500ee0dcc040838f00da001403b80811092200c034838f01b20afc1a680110052006401b803f005e0a3c2cd86bb00ce227c1574077800a0d3403b8bc700ea0022042c0ed001101de00282bf069a36bc01e8087095212ec1d2800503460d3415f8daf00d2200c06c80230b46077c02e80710f6e0044014801900660194211828f023a1b64042885d121207cc09384d10166011c38c83bd093e01dc2344087800a0d34401803f048e0022042c98f113a407c40e4081874a06a40988571043245540be80eb028501fe014802f008e4a4a02fc49f0426085c09281f5129a02ac2344003913a000a026c80d0099007e40680988027003c009401d803a007c2a5880f0ede412402f85fb00fa494446d401d803a001203cd2af095e18a203ac09d0d3a03b41188fe50156009202fc5d100bd0186215800880af03049a0404b88520022015c4250011009e4ca8997116e228c02b400d9126217c006401d849200562a7800980560054648880f0056005464885d3090a0354084800916be01d464785a30f6e077c13286cf003a4a1c0f48601190e16942488c89085e009c1698c8a804f12a419b401d802a324401585d3003a052c643401d802a3244084845725a6146c64585310ea2055401585d300ea323c0048b5f03be00742ff85a5191212a421785c5004d007601580151922174c242810904ca10e4057845725a6146c64585310ea205540f2800916be01d464785a30f6e1f040ef85f50b1a129c94b4015821200ac2ea84a5002a030c6444015805630ec00e8c8b002a31ac2b0804b15e90076793802a802b04243dc802b00122d7c0ef91450baa0e949858af522aa30ec00a84a51916035436c85c5191e0e342d191f5102e0f3c1548531190e3224217811d00f212a418a892b10ce242441781f309a211142464009805600241e781088013042401583b11922321c252801d183e30ec1e5800907161aec401859f00c101e66438cff191501d60008075102a000203ac55f003a0422039c6d900df0e8428987f2802f090c39086b9002d011e023802e80ab0e3c09181e500aa1f049698aed075201bc28e845b153202b202ac04100e2010c02a4071871600a202ac5f9005e048c4248049007a0e3c02a88030b3e056c01f80290846004403284a90d760e74086875b122e247c449827311760c641ad835d053e0824059843f24fe07e202ac055005101be969807515d901ae086918b1b1d) (q (ReplayFast.packedGroup 4 0x292c38584cc8007002c0098005000601a4038802f005200dc35d92851312006444b828f053e011c06b8054800700a400c800b002601a40178041004a4a140018980801701a400680190052009400d8833005a008c0ef8bc7001600f49858041097a0a5c36c80d515da0042005c83300520a3c019802500e200542cd87b70976004c00284a90a6a1714007805d002223340af86d90566264c01d924d00a6232c12a834d074a0ccc24084730ea2002a00dc0050bf2004c4cd800d004a001400c8bc7001e057c008400f8136006a006c019000a003409e801300520a3c007803d022a00dc181801d0021003e007800506a200542548025009e0104014828f0b361edc010801100be00dc0b080268043171436c875b00dd003e014828f000a004c0d1800e801b00140098029001a01040d1828f001f008401b830300210036014828f004a00145888023060e01c424f80150b3612ec0098351007200344c9800f018200ac01f826b006900fe37a8b2108d100d603082ed0aa62034031803c80573f947e6802a801f00141a88039093e005425d80cd06021cdc0b2800f22c200d47f2802b9c3a00aa01ac49f0026397c27c86f90069003e0078097046d00e604e80ed02e21a7406088951cbd0036449898307ee1c64180800d0166022a01ac0150976) (ReplayFast.packedGroup 2 0x49251000a000c005801500260004003802f0052009400c87b70b3601c435d9285051e26044c389890a2a005c4c7890d112e08fc00f838f06e60204024803703c20e7c40e8031057e0c1c1a6809b05fa0bec0088719022e4b3c38886d30daa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37994 : (runProg 6 (evenMask 217) (s37994,get4 s37994 0) p37994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h36 h39 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z7144,(R u1 Z3 1)⟩,⟨Z722,(R Z4292 u84 84),Z722,Z722⟩,⟨Z1849,(R Z5401 u84 84),Z1849,Z1849⟩,⟨(R Z2486 u80 80),Z6350,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z141,Z3498,Z7527,Z141⟩,⟨Z1003,Z4599,Z1003,Z1003⟩,⟨(R u39 Z1990 39),Z5693,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2615 113),Z6518,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,Z7725,(R u1 Z408 1)⟩,⟨Z1357,(R (R Z5011 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6649,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6142,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3079 124),Z6838,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,Z7208,(R u65 Z28 65)⟩,⟨(R u16 Z781 16),(R Z4351 u86 86),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1865,(R (R (R Z5455 u32 32) u86 86) u96 96),Z1865,Z1865⟩,⟨(R u113 Z2510 113),Z6374,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3539,Z7547,(R u1 Z195 1)⟩,⟨Z1120,Z4731,Z1120,Z1120⟩,⟨(R u120 Z2073 120),(R (R Z5736 u32 32) u96 96),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z3725,Z7786,Z478⟩,⟨Z1392,(R Z5057 u84 84),Z1392,Z1392⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨Z2963,Z6677,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z572 16),Z3892,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1568 29),(R (R Z5263 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z6184,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3095 124),Z6900,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,Z7274,(R u65 Z62 65)⟩,⟨Z894,Z4479,Z894,Z894⟩,⟨Z1935,(R (R (R Z5536 u32 32) u87 87) u96 96),Z1935,Z1935⟩,⟨(R u49 Z2528 49),Z6410,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3586,Z7582,(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4938 u84 84) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,(R Z5777 u36 36),Z2144,Z2144⟩,⟨(R u120 Z2762 120),Z6580,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z501,Z3762,Z7829,Z501⟩,⟨Z1416,(R Z5096 u86 86),Z1416,Z1416⟩,⟨(R (R Z2268 u36 36) u60 60),Z6064,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u124 Z2985 124),Z6712,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z595,(R (R Z4145 u32 32) u96 96),Z595,Z595⟩,⟨Z1730,(R (R (R Z5341 u32 32) u84 84) u96 96),Z1730,Z1730⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7013,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,Z7493,(R u1 Z99 1)⟩,⟨Z954,(R (R Z4531 u32 32) u96 96),Z954,Z954⟩,⟨Z1967,(R Z5610 u36 36),Z1967,Z1967⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3644,Z7618,(R Z321 u8 8)⟩,⟨Z1330,(R (R Z4969 u36 36) u87 87),Z1330,Z1330⟩,⟨Z2176,Z5942,Z2176,Z2176⟩,⟨(R u120 Z2867 120),Z6612,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,⟨(R u29 Z1483 29),(R (R Z5139 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2287 124),Z6100,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3022 u60 60),Z6798,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4227,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1762,(R (R (R Z5368 u32 32) u84 84) u96 96),Z1762,Z1762⟩,⟨(R u16 Z2442 16),Z6264,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3208,Z7089,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3291 124),Z7154,(R u1 Z11 1)⟩,⟨(R u16 Z732 16),(R Z4309 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1853,(R Z5410 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2493 49),Z6359,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3506,Z7534,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1010 u24 24),Z4619,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1998 39),(R (R (R Z5710 u32 32) u36 36) u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6530,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z426 1),Z3707,Z7734,(R u1 Z426 1)⟩,⟨Z1364,(R Z5016 u36 36),Z1364,Z1364⟩,⟨Z2206,Z5993,Z2206,Z2206⟩,⟨(R u49 Z2907 49),Z6654,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,⟨(R u29 Z1508 29),(R Z5199 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3083 124),Z6858,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z7213,(R u65 Z34 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z4380 u32 32) u87 87) u96 96),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1869,(R (R (R Z5462 u32 32) u86 86) u96 96),Z1869,Z1869⟩,⟨(R u113 Z2514 113),Z6380,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,Z7552,(R u65 Z226 65)⟩,⟨Z1167,Z4912,Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R (R Z5742 u32 32) u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2714 113),Z6560,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z3732,Z7798,Z485⟩,⟨Z1400,(R (R Z5074 u84 84) u87 87),Z1400,Z1400⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R Z2967 u60 60),Z6682,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4067 u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1595 93),Z5292,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z6199,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3099 124),Z6950,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,Z7311,(R u65 Z66 65)⟩,⟨Z929,Z4507,Z929,Z929⟩,⟨Z1941,(R (R Z5546 u36 36) u87 87),Z1941,Z1941⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3594,Z7588,Z282⟩,⟨Z1304,(R (R Z4942 u36 36) u84 84),Z1304,Z1304⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨(R u120 Z2774 120),Z6588,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z506,Z3771,Z7844,Z506⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5106 u87 87),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2273,Z6074,Z2273,Z2273⟩,⟨Z2989,Z6743,Z2989,Z2989⟩⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,⟨(R Z1736 u36 36),(R Z5347 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u45 Z2395 45),Z6224,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3169,Z7026,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3460,Z7497,(R u1 Z103 1)⟩,⟨Z982,(R (R Z4535 u32 32) u96 96),Z982,Z982⟩,⟨Z1973,Z5623,Z1973,Z1973⟩,⟨(R u49 Z2587 49),Z6448,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3671,Z7626,(R u72 Z380 72)⟩,⟨Z1336,(R Z4981 u36 36),Z1336,Z1336⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨(R u120 Z2872 120),Z6624,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z537,Z3843,Z537,Z537⟩,⟨(R u93 Z1487 93),(R (R Z5146 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6115,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3028 124),Z6803,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1783 39),(R (R Z5375 u36 36) u84 84),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2452,Z6272,Z2452,Z2452⟩,⟨Z3228,Z7093,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3298 120),Z7165,(R u65 Z20 65)⟩,⟨Z768,(R (R (R Z4327 u32 32) u86 86) u96 96),Z768,Z768⟩,⟨Z1857,(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96),Z1857,Z1857⟩,⟨(R u49 Z2498 49),Z6365,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3527,Z7539,(R u72 Z172 72)⟩,⟨(R u29 Z1057 29),Z4655,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2030,(R (R (R Z5716 u32 32) u36 36) u96 96),Z2030,Z2030⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z6536,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,Z7747,(R u65 Z446 65)⟩,⟨Z1374,Z5024,Z1374,Z1374⟩,⟨Z2211,Z6000,Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6662,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨(R u93 Z1533 93),(R (R (R Z5224 u32 32) u87 87) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z6160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3087 124),Z6868,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z7220,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4430 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1879 45),(R Z5476 u86 86),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3569,Z7557,Z244⟩,⟨Z1174,Z4924,Z1174,Z1174⟩,⟨(R u109 Z2115 109),(R Z5754 u36 36),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2734,Z6566,Z2734,Z2734⟩⟩,⟨⟨Z491,Z3738,Z7808,Z491⟩,⟨Z1407,(R Z5081 u84 84),Z1407,Z1407⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨(R Z2972 u60 60),Z6692,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z580,(R (R Z4080 u32 32) u96 96),Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5316 u32 32) u84 84) u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),Z6203,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3103 124),Z6954,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7346,(R u65 Z70 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4516 u32 32) u36 36) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1948,(R (R (R Z5598 u32 32) u36 36) u96 96),Z1948,Z1948⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z3620,Z7605,Z291⟩,⟨Z1311,(R Z4947 u84 84),Z1311,Z1311⟩,⟨Z2158,Z5806,Z2158,Z2158⟩,⟨(R u39 Z2801 39),Z6599,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z510,Z3794,Z510,Z510⟩,⟨(R u124 Z1455 124),(R Z5117 u36 36),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2277,Z6082,Z2277,Z2277⟩,⟨Z2999,Z6753,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),(R Z4190 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1751,(R Z5356 u84 84),Z1751,Z1751⟩,⟨(R u109 Z2409 109),Z6232,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3180,Z7039,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z7514,(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R (R Z4548 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1978 39),(R (R Z5657 u32 32) u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2591 49),Z6502,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3677,Z7704,(R u72 Z386 72)⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨Z2184,Z5964,Z2184,Z2184⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6630,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z543,Z3852,Z543,Z543⟩,⟨(R u93 Z1491 93),(R Z5151 u36 36),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6128,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3032 124),Z6811,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z689,(R (R (R Z4271 u32 32) u84 84) u96 96),Z689,Z689⟩,⟨(R Z1813 u103 103),(R (R Z5381 u36 36) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2456,Z6282,Z2456,Z2456⟩,⟨Z3235,Z7102,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7202,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R Z4343 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1861,(R (R (R Z5432 u32 32) u86 86) u96 96),Z1861,Z1861⟩,⟨(R u113 Z2506 113),Z6369,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3533,Z7543,(R u72 Z180 72)⟩,⟨Z1114,Z4689,Z1114,Z1114⟩,⟨(R u72 Z2069 72),(R (R Z5723 u32 32) u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2662 124),Z6542,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z469,Z3719,Z7761,Z469⟩,⟨Z1383,Z5041,Z1383,Z1383⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨Z2946,Z6670,Z2946,Z2946⟩⟩,⟨⟨Z568,Z3885,Z568,Z568⟩,⟨(R u29 Z1564 29),(R (R (R Z5258 u32 32) u36 36) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6172,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3091 124),Z6876,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7247,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,(R (R (R Z5521 u32 32) u87 87) u96 96),Z1924,Z1924⟩,⟨(R u49 Z2524 49),Z6399,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z257,Z3578,Z7562,Z257⟩,⟨(R u29 Z1261 29),Z4930,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,(R Z5760 u36 36),Z2133,Z2133⟩,⟨Z2752,Z6573,Z2752,Z2752⟩⟩,⟨⟨Z497,Z3758,Z7819,Z497⟩,⟨Z1411,(R (R (R Z5091 u32 32) u86 86) u96 96),Z1411,Z1411⟩,⟨Z2255,Z6050,Z2255,Z2255⟩,⟨Z2978,Z6704,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z584 16),Z4102,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5322 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2381,Z6210,Z2381,Z2381⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6991,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7382,(R u1 Z89 1)⟩,⟨Z942,(R (R Z4526 u32 32) u96 96),Z942,Z942⟩,⟨Z1957,(R (R Z5603 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3637,Z7611,(R u39 Z316 39)⟩,⟨Z1323,(R (R (R Z4955 u32 32) u86 86) u96 96),Z1323,Z1323⟩,⟨Z2166,Z5874,Z2166,Z2166⟩,⟨(R u39 Z2807 39),Z6604,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z519,Z3800,Z519,Z519⟩,⟨(R u29 Z1475 29),Z5132,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2282 124),Z6092,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3017,Z6761,Z3017,Z3017⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4210 u32 32) u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1756,(R (R (R (R Z5363 u32 32) u36 36) u84 84) u96 96),Z1756,Z1756⟩,⟨(R u109 Z2421 109),Z6254,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3203,Z7085,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7518,(R u65 Z127 65)⟩,⟨Z993,(R Z4556 u36 36),Z993,Z993⟩,⟨(R u39 Z1984 39),(R Z5666 u36 36),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2605 113),Z6510,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3683,Z7717,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1353,(R (R Z5005 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6640,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z547,Z3857,Z547,Z547⟩,⟨(R u93 Z1495 93),Z5159,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z6831,Z3038,Z3038⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4276 u36 36) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1845,(R Z5388 u84 84),Z1845,Z1845⟩,⟨Z2482,Z6289,Z2482,Z2482⟩,⟨Z3258,Z7123,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,Z7145,(R u1 Z5 1)⟩,⟨Z724,(R Z4293 u84 84),Z724,Z724⟩,⟨Z1850,(R Z5402 u84 84),Z1850,Z1850⟩,⟨(R Z2487 u80 80),Z6352,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z149,Z3500,Z7531,Z149⟩,⟨Z1004,Z4602,Z1004,Z1004⟩,⟨(R u39 Z1993 39),Z5700,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2616 113),Z6520,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3696,Z7726,(R u1 Z414 1)⟩,⟨Z1358,(R Z5012 u36 36),Z1358,Z1358⟩,⟨Z2199,Z5989,Z2199,Z2199⟩,⟨(R u120 Z2887 120),Z6650,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),Z6839,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,Z7209,(R u65 Z29 65)⟩,⟨(R u16 Z784 16),(R Z4367 u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1866,(R (R (R Z5457 u32 32) u86 86) u96 96),Z1866,Z1866⟩,⟨(R u113 Z2511 113),Z6375,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3540,Z7548,(R u1 Z200 1)⟩,⟨(R Z1121 u24 24),(R Z4905 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z5737 u32 32) u96 96),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z2705,Z6552,Z2705,Z2705⟩⟩,⟨⟨Z480,Z3726,Z7789,Z480⟩,⟨Z1394,(R (R Z5062 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨Z2964,Z6678,Z2964,Z2964⟩⟩,⟨⟨Z573,Z4050,Z573,Z573⟩,⟨(R u29 Z1569 29),(R (R Z5266 u32 32) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),Z6192,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3096 124),Z6909,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,Z7285,(R u65 Z63 65)⟩,⟨Z896,Z4487,Z896,Z896⟩,⟨Z1936,(R (R (R Z5537 u32 32) u87 87) u96 96),Z1936,Z1936⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3589,Z7583,(R Z273 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4939 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R Z5781 u36 36),Z2145,Z2145⟩,⟨(R u120 Z2763 120),Z6582,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z502,Z3763,Z7833,Z502⟩,⟨Z1421,(R Z5103 u87 87),Z1421,Z1421⟩,⟨Z2270,Z6068,Z2270,Z2270⟩,⟨(R u124 Z2986 124),Z6734,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z599,(R (R Z4146 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1733 u36 36),(R (R Z5342 u36 36) u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u45 Z2386 45),Z6217,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7015,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7494,(R u1 Z100 1)⟩,⟨Z959,(R (R Z4532 u32 32) u96 96),Z959,Z959⟩,⟨Z1969,(R Z5611 u36 36),Z1969,Z1969⟩,⟨(R u49 Z2577 49),Z6444,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3647,Z7622,(R u72 Z328 72)⟩,⟨Z1332,(R Z4972 u87 87),Z1332,Z1332⟩,⟨Z2177,Z5946,Z2177,Z2177⟩,⟨(R u120 Z2869 120),Z6614,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z533,Z3813,Z533,Z533⟩,⟨(R u93 Z1484 93),(R (R Z5141 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z6102,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R Z3023 u60 60),Z6799,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4229,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1763,(R (R (R Z5371 u32 32) u84 84) u96 96),Z1763,Z1763⟩,⟨(R u16 Z2444 16),Z6266,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3209,Z7090,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z3292 120),Z7158,(R u1 Z12 1)⟩,⟨Z741,(R (R Z4314 u86 86) u87 87),Z741,Z741⟩,⟨Z1854,(R Z5411 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2494 49),Z6360,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3509,Z7535,(R Z165 u36 36)⟩,⟨(R Z1011 u24 24),Z4649,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1999 39),(R (R (R Z5711 u32 32) u36 36) u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6532,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7735,(R u65 Z434 65)⟩,⟨Z1368,(R Z5020 u36 36),Z1368,Z1368⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u49 Z2908 49),Z6656,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,⟨(R u29 Z1509 29),(R Z5203 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3084 124),Z6862,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z7214,Z35⟩,⟨(R (R u16 (R Z802 u8 8) 16) u32 32),(R Z4402 u87 87),(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R u16 (R Z802 u8 8) 16) u32 32)⟩,⟨Z1870,(R (R (R Z5463 u32 32) u86 86) u96 96),Z1870,Z1870⟩,⟨(R u113 Z2515 113),Z6381,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3564,Z7553,(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4916,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2090 45),(R (R Z5745 u32 32) u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2719 113),Z6562,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,Z3733,Z7799,Z486⟩,⟨Z1402,(R (R (R Z5077 u32 32) u84 84) u96 96),Z1402,Z1402⟩,⟨Z2239,Z6024,Z2239,Z2239⟩,⟨(R Z2968 u60 60),Z6683,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4077 u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5298,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2359 109),Z6200,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3100 124),Z6951,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,Z7312,(R u65 Z67 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R (R Z4513 u32 32) u36 36) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1943,(R Z5576 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3595,Z7600,(R u72 Z284 72)⟩,⟨Z1307,(R Z4943 u84 84),Z1307,Z1307⟩,⟨Z2154,Z5801,Z2154,Z2154⟩,⟨Z2777,Z6592,Z2777,Z2777⟩⟩,⟨⟨Z507,Z3773,Z7845,Z507⟩,⟨Z1442,(R Z5109 u87 87),Z1442,Z1442⟩,⟨(R u124 Z2274 124),Z6076,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2990,Z6748,Z2990,Z2990⟩⟩,⟨⟨Z606,Z4165,Z606,Z606⟩,⟨Z1737,(R (R (R Z5352 u32 32) u84 84) u96 96),Z1737,Z1737⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6226,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3172,Z7027,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z7498,(R u1 Z104 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4536 u32 32) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1974,(R (R (R Z5653 u32 32) u36 36) u96 96),Z1974,Z1974⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3672,Z7629,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1341,(R (R Z4991 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2181,Z5958,Z2181,Z2181⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6625,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z539,Z3847,Z539,Z539⟩,⟨(R u93 Z1488 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6116,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3029 124),Z6805,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z671,(R (R Z4253 u84 84) u86 86),Z671,Z671⟩,⟨(R Z1789 u36 36),(R (R Z5376 u36 36) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u16 Z2453 16),Z6274,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3229,Z7094,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u120 Z3301 120) 124),Z7166,(R u65 Z21 65)⟩,⟨Z769,(R (R (R Z4328 u32 32) u86 86) u96 96),Z769,Z769⟩,⟨Z1858,(R (R Z5422 u86 86) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2499 49),Z6366,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3528,Z7540,(R u72 Z174 72)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4667,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u39 Z2032 39),(R (R Z5718 u32 32) u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z6538,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,Z7749,(R u65 Z447 65)⟩,⟨Z1380,Z5027,Z1380,Z1380⟩,⟨Z2212,Z6001,Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨(R u93 Z1536 93),(R (R Z5236 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3088 124),Z6869,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z7221,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1905 109),(R Z5498 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2521 113),Z6388,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3572,Z7558,Z247⟩,⟨Z1254,(R (R Z4926 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5755 u36 36),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2742,Z6568,Z2742,Z2742⟩⟩,⟨⟨Z492,Z3739,Z7810,Z492⟩,⟨Z1408,(R Z5082 u84 84),Z1408,Z1408⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨(R u124 Z2973 124),Z6696,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z581,(R Z4083 u36 36),Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5317 u36 36) u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z6204,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3104 124),Z6955,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3420,Z7347,(R u65 Z71 65)⟩,⟨(R Z934 u86 86),(R (R Z4518 u32 32) u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1949,(R (R Z5599 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3632,Z7606,(R Z298 u86 86)⟩,⟨Z1315,(R Z4950 u84 84),Z1315,Z1315⟩,⟨Z2159,Z5816,Z2159,Z2159⟩,⟨Z2802,Z6600,Z2802,Z2802⟩⟩,⟨⟨Z511,Z3795,Z511,Z511⟩,⟨(R (R Z1460 u84 84) u96 96),Z5120,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u124 Z2278 124),Z6084,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3011,Z6754,Z3011,Z3011⟩⟩,⟨⟨(R Z613 u80 80),(R Z4195 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1752,(R Z5357 u84 84),Z1752,Z1752⟩,⟨(R u109 Z2411 109),Z6238,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3181,Z7054,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3470,Z7515,(R u65 Z118 65)⟩,⟨(R Z988 u87 87),(R (R Z4550 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z1981 39),(R (R Z5658 u32 32) u96 96),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2602 113),Z6504,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3679,Z7706,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1348,Z5000,Z1348,Z1348⟩,⟨Z2185,Z5966,Z2185,Z2185⟩,⟨(R u120 Z2877 120),Z6632,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,⟨(R u93 Z1492 93),(R Z5152 u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3033 124),Z6812,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z696,(R (R Z4273 u36 36) u84 84),Z696,Z696⟩,⟨(R Z1814 u103 103),(R Z5383 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2466,Z6284,Z2466,Z2466⟩,⟨Z3237,Z7103,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7204,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R Z4345 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1862,(R (R (R Z5443 u32 32) u86 86) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2507 113),Z6370,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3534,Z7544,Z182⟩,⟨(R Z1116 u24 24),Z4702,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 Z2070 120),(R (R Z5724 u32 32) u96 96),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6544,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z471,Z3721,Z7769,Z471⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨Z2225,Z6008,Z2225,Z2225⟩,⟨Z2952,Z6672,Z2952,Z2952⟩⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,⟨(R u29 Z1565 29),(R (R Z5259 u32 32) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6178,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3092 124),Z6877,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,Z7253,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4470 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1925,(R (R (R (R Z5532 u32 32) u36 36) u87 87) u96 96),Z1925,Z1925⟩,⟨(R u49 Z2525 49),Z6400,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3579,Z7563,Z264⟩,⟨(R u29 Z1266 29),Z4931,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,(R Z5768 u36 36),Z2136,Z2136⟩,⟨Z2754,Z6576,Z2754,Z2754⟩⟩,⟨⟨Z498,Z3759,Z7823,Z498⟩,⟨Z1412,(R (R Z5092 u36 36) u86 86),Z1412,Z1412⟩,⟨(R (R Z2263 u36 36) u60 60),Z6052,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2979,Z6705,Z2979,Z2979⟩⟩,⟨⟨Z585,Z4104,Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5329 u32 32) u84 84) u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6211,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6994,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z7390,(R u1 Z90 1)⟩,⟨Z943,(R (R Z4527 u32 32) u96 96),Z943,Z943⟩,⟨Z1960,(R (R Z5606 u32 32) u96 96),Z1960,Z1960⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z3639,Z7612,Z317⟩,⟨Z1327,(R Z4959 u86 86),Z1327,Z1327⟩,⟨Z2170,Z5922,Z2170,Z2170⟩,⟨(R u120 Z2815 120),Z6606,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z522,Z3808,Z522,Z522⟩,⟨(R u29 Z1477 29),Z5136,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2283,Z6094,Z2283,Z2283⟩,⟨Z3018,Z6772,Z3018,Z3018⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4211 u32 32) u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1759,(R (R (R Z5364 u32 32) u84 84) u96 96),Z1759,Z1759⟩,⟨(R u109 Z2424 109),Z6256,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3205,Z7086,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7521,(R u65 Z128 65)⟩,⟨Z997,(R Z4566 u36 36),Z997,Z997⟩,⟨(R u39 Z1986 39),(R Z5667 u36 36),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2612 113),Z6512,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3684,Z7718,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1354,(R (R Z5006 u32 32) u96 96),Z1354,Z1354⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6642,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,⟨(R u93 Z1497 93),Z5160,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z6832,Z3043,Z3043⟩⟩,⟨⟨(R Z719 u80 80),(R Z4277 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1846,(R Z5389 u84 84),Z1846,Z1846⟩,⟨(R Z2483 u80 80),Z6291,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3259,Z7127,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,Z7147,(R u1 Z6 1)⟩,⟨(R u16 Z729 16),(R Z4294 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1851,(R Z5403 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2490 49),Z6357,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3503,Z7532,(R Z162 u8 8)⟩,⟨Z1005,Z4603,Z1005,Z1005⟩,⟨(R u39 Z1995 39),Z5701,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2617 113),Z6524,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3697,Z7729,(R u1 Z415 1)⟩,⟨Z1359,(R Z5014 u36 36),Z1359,Z1359⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u49 Z2895 49),Z6651,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R (R Z5197 u32 32) u84 84) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6148,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3081 124),Z6849,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7210,(R u65 Z31 65)⟩,⟨(R u16 Z790 16),(R (R (R Z4378 u32 32) u87 87) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1867,(R (R (R Z5458 u32 32) u86 86) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2512 113),Z6376,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,Z7549,(R u1 Z206 1)⟩,⟨Z1160,(R (R Z4910 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u120 (R u72 Z2076 72) 120),(R (R Z5738 u32 32) u96 96),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u113 Z2708 113),Z6556,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,Z3727,Z7793,Z481⟩,⟨Z1395,(R Z5063 u36 36),Z1395,Z1395⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨Z574,(R Z4058 u84 84),Z574,Z574⟩,⟨(R u93 Z1591 93),(R (R Z5267 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6194,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3097 124),Z6911,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z7290,(R u65 Z64 65)⟩,⟨Z906,Z4494,Z906,Z906⟩,⟨Z1937,(R (R (R Z5540 u32 32) u87 87) u96 96),Z1937,Z1937⟩,⟨(R u49 Z2530 49),Z6415,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3591,Z7584,(R u72 Z275 72)⟩,⟨(R u93 Z1292 93),(R Z4940 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,(R Z5788 u36 36),Z2150,Z2150⟩,⟨(R u120 Z2771 120),Z6584,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z503,Z3765,Z7835,Z503⟩,⟨Z1427,(R (R (R Z5104 u32 32) u87 87) u96 96),Z1427,Z1427⟩,⟨(R u124 Z2271 124),Z6070,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2987 124),Z6737,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z600,(R (R Z4147 u32 32) u96 96),Z600,Z600⟩,⟨(R Z1734 u36 36),(R Z5343 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6220,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7017,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7495,(R u1 Z101 1)⟩,⟨Z960,(R (R Z4533 u32 32) u96 96),Z960,Z960⟩,⟨Z1971,(R Z5612 u36 36),Z1971,Z1971⟩,⟨(R u49 Z2578 49),Z6446,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3649,Z7623,(R u72 Z331 72)⟩,⟨Z1333,(R Z4978 u87 87),Z1333,Z1333⟩,⟨Z2178,Z5950,Z2178,Z2178⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6616,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z534,Z3823,Z534,Z534⟩,⟨(R u93 Z1485 93),(R (R Z5142 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,Z6113,Z2290,Z2290⟩,⟨(R Z3024 u60 60),Z6800,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4232,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R (R Z5372 u32 32) u84 84) u96 96),Z1765,Z1765⟩,⟨(R u16 Z2445 16),Z6268,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3211,Z7091,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u120 Z3295 120) 124),Z7162,(R u1 Z18 1)⟩,⟨Z750,(R Z4319 u86 86),Z750,Z750⟩,⟨Z1855,(R Z5417 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2496 49),Z6362,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3510,Z7536,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1015 u24 24),Z4651,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z2001 39),(R (R (R Z5712 u32 32) u36 36) u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6533,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z7739,(R u65 Z440 65)⟩,⟨Z1369,Z5022,Z1369,Z1369⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,⟨(R u29 Z1510 29),(R (R (R Z5211 u32 32) u86 86) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6156,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3085 124),Z6863,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7216,(R u1 Z36 1)⟩,⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R Z4426 u32 32) u96 96),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨Z1871,(R (R Z5464 u36 36) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,Z7554,(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4919,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2107,(R (R Z5746 u32 32) u96 96),Z2107,Z2107⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z3735,Z7803,Z488⟩,⟨Z1403,(R (R Z5078 u36 36) u84 84),Z1403,Z1403⟩,⟨Z2240,Z6026,Z2240,Z2240⟩,⟨(R Z2969 u60 60),Z6684,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4078 u32 32) u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),Z6201,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3101 124),Z6952,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,Z7316,(R u65 Z68 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R (R Z4514 u32 32) u36 36) u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1945,(R Z5579 u87 87),Z1945,Z1945⟩,⟨(R u113 Z2551 113),Z6421,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3596,Z7601,(R u72 Z286 72)⟩,⟨Z1309,(R Z4945 u84 84),Z1309,Z1309⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨(R Z2785 u86 86),Z6596,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z508,Z3774,Z7846,Z508⟩,⟨(R u124 Z1443 124),(R Z5113 u87 87),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2275,Z6078,Z2275,Z2275⟩,⟨Z2991,Z6750,Z2991,Z2991⟩⟩,⟨⟨Z607,Z4166,Z607,Z607⟩,⟨Z1749,(R (R Z5353 u36 36) u84 84),Z1749,Z1749⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6228,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3175,Z7029,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z7500,(R u65 Z115 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4546 u32 32) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1975,(R (R Z5654 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u49 Z2589 49),Z6498,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3674,Z7688,(R u72 Z383 72)⟩,⟨Z1343,(R Z4992 u36 36),Z1343,Z1343⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨(R u120 Z2874 120),Z6626,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z541,Z3848,Z541,Z541⟩,⟨(R u93 Z1489 93),(R Z5148 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2308 45),Z6120,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3030 124),Z6807,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4266 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1800,(R (R Z5377 u36 36) u84 84),Z1800,Z1800⟩,⟨(R u16 Z2454 16),Z6276,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3232,Z7096,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3304 120),Z7169,(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R (R Z4330 u36 36) u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1859,(R (R Z5426 u86 86) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2502 49),Z6367,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z176,Z3530,Z7541,Z176⟩,⟨Z1101,Z4671,Z1101,Z1101⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R Z5719 u32 32) u96 96),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6540,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z455,Z3716,Z7750,Z455⟩,⟨Z1381,Z5037,Z1381,Z1381⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z6666,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3883,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5247 u32 32) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2332 45),Z6168,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3089 124),Z6873,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7241,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1906 109),(R (R (R Z5510 u32 32) u87 87) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2522,Z6392,Z2522,Z2522⟩⟩,⟨⟨Z255,Z3574,Z7559,Z255⟩,⟨(R u29 Z1255 29),(R Z4927 u36 36),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z5756 u36 36),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2743,Z6570,Z2743,Z2743⟩⟩,⟨⟨Z495,Z3741,Z7811,Z495⟩,⟨Z1409,(R (R Z5088 u86 86) u87 87),Z1409,Z1409⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨(R u124 Z2975 124),Z6698,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4087,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5318 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z6206,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3105,Z6958,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z87,Z3422,Z7352,Z87⟩,⟨Z936,(R (R Z4519 u32 32) u96 96),Z936,Z936⟩,⟨Z1951,(R (R Z5601 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3633,Z7607,Z300⟩,⟨Z1321,(R Z4951 u84 84),Z1321,Z1321⟩,⟨Z2161,Z5841,Z2161,Z2161⟩,⟨Z2805,Z6602,Z2805,Z2805⟩⟩,⟨⟨Z512,Z3797,Z512,Z512⟩,⟨(R u29 Z1469 29),(R (R Z5127 u32 32) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2280 124),Z6088,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3012,Z6757,Z3012,Z3012⟩⟩,⟨⟨(R Z614 u80 80),Z4203,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1753,(R Z5358 u84 84),Z1753,Z1753⟩,⟨(R u109 Z2412 109),Z6240,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3182,Z7082,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3471,Z7516,(R u65 Z125 65)⟩,⟨Z991,(R (R Z4551 u32 32) u96 96),Z991,Z991⟩,⟨(R u39 Z1982 39),(R (R Z5661 u32 32) u96 96),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u113 Z2603 113),Z6505,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3680,Z7711,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1349,(R (R (R Z5002 u32 32) u36 36) u96 96),Z1349,Z1349⟩,⟨Z2186,Z5968,Z2186,Z2186⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6634,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z545,Z3855,Z545,Z545⟩,⟨(R u93 Z1493 93),(R Z5156 u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6131,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3034 124),Z6813,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z714,(R (R Z4274 u36 36) u84 84),Z714,Z714⟩,⟨Z1815,(R Z5384 u84 84),Z1815,Z1815⟩,⟨Z2472,Z6286,Z2472,Z2472⟩,⟨Z3254,Z7106,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7206,(R u65 Z26 65)⟩,⟨Z776,(R Z4347 u86 86),Z776,Z776⟩,⟨Z1863,(R Z5448 u86 86),Z1863,Z1863⟩,⟨(R u113 Z2508 113),Z6371,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3536,Z7545,(R u72 Z185 72)⟩,⟨(R Z1117 u24 24),Z4703,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u72 Z2071 72),(R (R Z5732 u32 32) u96 96),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6546,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z472,Z3722,Z7771,Z472⟩,⟨Z1385,Z5045,Z1385,Z1385⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨Z2953,Z6674,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z570 16),Z3888,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1566 29),(R (R Z5261 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6180,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3093 124),Z6880,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7265,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4471 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1930,(R (R (R Z5533 u32 32) u87 87) u96 96),Z1930,Z1930⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z266,Z3581,Z7565,Z266⟩,⟨(R u29 Z1267 29),Z4932,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2138,(R Z5769 u36 36),Z2138,Z2138⟩,⟨(R Z2755 u56 56),Z6578,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z499,Z3760,Z7825,Z499⟩,⟨Z1413,(R Z5093 u86 86),Z1413,Z1413⟩,⟨(R (R Z2266 u36 36) u60 60),Z6060,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z2983 124),Z6707,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z593,(R Z4126 u84 84),Z593,Z593⟩,⟨Z1712,(R (R (R Z5330 u36 36) u84 84) u87 87),Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7008,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7490,(R u1 Z91 1)⟩,⟨Z944,(R (R Z4528 u32 32) u96 96),Z944,Z944⟩,⟨Z1962,(R (R Z5607 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2574,Z6436,Z2574,Z2574⟩⟩,⟨⟨(R u39 Z319 39),Z3641,Z7614,(R u39 Z319 39)⟩,⟨Z1328,(R Z4965 u86 86),Z1328,Z1328⟩,⟨Z2171,Z5935,Z2171,Z2171⟩,⟨(R u120 Z2818 120),Z6608,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z524,Z3809,Z524,Z524⟩,⟨(R u29 Z1478 29),Z5137,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2284 124),Z6096,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3020 u60 60),Z6793,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z618,(R (R Z4212 u32 32) u96 96),Z618,Z618⟩,⟨Z1760,(R (R (R Z5366 u32 32) u84 84) u96 96),Z1760,Z1760⟩,⟨(R Z2433 u103 103),Z6261,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3206,Z7087,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,Z7522,(R u65 Z129 65)⟩,⟨Z998,(R Z4570 u36 36),Z998,Z998⟩,⟨(R u39 Z1987 39),Z5674,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2613 113),Z6514,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3686,Z7722,(R (R u72 Z401 72) u80 80)⟩,⟨Z1355,(R (R Z5007 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2191,Z5980,Z2191,Z2191⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6644,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,⟨(R u93 Z1498 93),Z5163,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6138,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,Z6833,Z3044,Z3044⟩⟩,⟨⟨(R Z720 u80 80),(R Z4280 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1847,(R Z5397 u84 84),Z1847,Z1847⟩,⟨(R Z2484 u80 80),Z6292,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3260,Z7138,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3286 u32 32) u56 56) u60 60),Z7151,(R u1 Z9 1)⟩,⟨(R u16 Z730 16),(R Z4305 u84 84),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1852,(R Z5406 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2492 49),Z6358,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3505,Z7533,(R (R Z163 u8 8) u36 36)⟩,⟨Z1009,Z4615,Z1009,Z1009⟩,⟨(R u39 Z1996 39),(R (R (R Z5708 u32 32) u36 36) u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2628,Z6528,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z421 1),Z3704,Z7731,(R u1 Z421 1)⟩,⟨Z1360,(R Z5015 u36 36),Z1360,Z1360⟩,⟨Z2205,Z5992,Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z6652,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,⟨(R u29 Z1507 29),(R (R Z5198 u36 36) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6150,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3082 124),Z6856,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7211,(R u65 Z32 65)⟩,⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R (R Z4379 u32 32) u87 87) u96 96),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1868,(R (R (R Z5459 u32 32) u86 86) u96 96),Z1868,Z1868⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3543,Z7551,(R u65 Z221 65)⟩,⟨Z1165,(R Z4911 u36 36),Z1165,Z1165⟩,⟨Z2083,(R (R Z5741 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u113 Z2713 113),Z6558,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z3729,Z7797,Z483⟩,⟨Z1396,Z5068,Z1396,Z1396⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨Z2966,Z6681,Z2966,Z2966⟩⟩,⟨⟨Z575,(R Z4063 u86 86),Z575,Z575⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6196,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3098 124),Z6946,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z7309,(R u65 Z65 65)⟩,⟨Z907,Z4495,Z907,Z907⟩,⟨Z1940,(R (R (R Z5541 u32 32) u87 87) u96 96),Z1940,Z1940⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3593,Z7587,(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z4941 u32 32) u84 84) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R u120 Z2772 120),Z6586,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z504,Z3767,Z7836,Z504⟩,⟨(R Z1437 u60 60),(R (R Z5105 u36 36) u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2272,Z6072,Z2272,Z2272⟩,⟨(R u124 Z2988 124),Z6742,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z601,(R (R Z4148 u32 32) u96 96),Z601,Z601⟩,⟨(R Z1735 u36 36),(R Z5345 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u45 Z2394 45),Z6222,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z7018,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,Z7496,(R u1 Z102 1)⟩,⟨Z962,(R (R Z4534 u32 32) u96 96),Z962,Z962⟩,⟨Z1972,(R Z5616 u36 36),Z1972,Z1972⟩,⟨(R u49 Z2579 49),Z6447,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3651,Z7625,(R (R Z352 u87 87) u103 103)⟩,⟨Z1335,(R (R Z4980 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨(R u120 Z2871 120),Z6620,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z536,Z3830,Z536,Z536⟩,⟨(R u93 Z1486 93),(R (R Z5143 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6114,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),Z6801,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4235,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1782 39),(R (R Z5373 u36 36) u84 84),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u16 Z2451 16),Z6270,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3216,Z7092,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3296 124),Z7163,(R u65 Z19 65)⟩,⟨Z767,(R (R (R Z4326 u32 32) u86 86) u96 96),Z767,Z767⟩,⟨Z1856,(R (R Z5419 u86 86) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2497 49),Z6364,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3512,Z7538,(R (R Z167 u8 8) u36 36)⟩,⟨(R u29 Z1044 29),Z4652,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2003 39),(R (R (R Z5715 u32 32) u36 36) u96 96),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6535,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,Z7741,(R u65 Z441 65)⟩,⟨Z1370,Z5023,Z1370,Z1370⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6660,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,⟨(R u93 Z1532 93),(R Z5217 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R u124 Z3086 124),Z6865,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z7219,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4427 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5468 u36 36) u86 86),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3568,Z7556,(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),(R Z4923 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z5752 u32 32) u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2731,Z6565,Z2731,Z2731⟩⟩,⟨⟨Z489,Z3737,Z7807,Z489⟩,⟨Z1406,(R Z5079 u84 84),Z1406,Z1406⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨(R Z2970 u60 60),Z6688,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4079 u32 32) u96 96),Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2361 109),Z6202,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3102 124),Z6953,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z7321,(R u65 Z69 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R Z4515 u32 32) u36 36) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1946,(R (R Z5587 u32 32) u96 96),Z1946,Z1946⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3613,Z7604,(R u72 Z288 72)⟩,⟨Z1310,(R Z4946 u84 84),Z1310,Z1310⟩,⟨Z2157,Z5805,Z2157,Z2157⟩,⟨Z2787,Z6598,Z2787,Z2787⟩⟩,⟨⟨Z509,Z3793,Z7848,Z509⟩,⟨(R u124 Z1449 124),(R (R Z5116 u32 32) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),Z6080,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2997,Z6751,Z2997,Z2997⟩⟩,⟨⟨Z611,Z4170,Z611,Z611⟩,⟨Z1750,(R Z5354 u84 84),Z1750,Z1750⟩,⟨(R u45 Z2398 45),Z6231,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3176,Z7033,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7513,(R u65 Z116 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4547 u32 32) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1976,(R (R Z5656 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u49 Z2590 49),Z6500,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3675,Z7696,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1344,Z4993,Z1344,Z1344⟩,⟨Z2183,Z5962,Z2183,Z2183⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6628,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z542,Z3850,Z542,Z542⟩,⟨(R u93 Z1490 93),(R Z5150 u36 36),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3031 124),Z6810,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z688,(R (R (R Z4270 u32 32) u84 84) u96 96),Z688,Z688⟩,⟨(R Z1812 u103 103),(R (R Z5380 u36 36) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u16 Z2455 16),Z6280,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3234,Z7099,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u120 Z3307 120) 124),Z7181,(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R Z4334 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1860,(R (R Z5430 u86 86) u87 87),Z1860,Z1860⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3531,Z7542,(R u72 Z178 72)⟩,⟨Z1112,Z4675,Z1112,Z1112⟩,⟨(R u120 Z2068 120),(R (R Z5720 u32 32) u96 96),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2660 120),Z6541,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z459,Z3718,Z7760,Z459⟩,⟨Z1382,Z5040,Z1382,Z1382⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z6170,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3090 124),Z6874,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z7246,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1920 u103 103),(R (R Z5511 u36 36) u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2523 49),Z6396,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z3575,Z7560,Z256⟩,⟨(R u29 Z1260 29),Z4928,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),(R Z5759 u36 36),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2751,Z6572,Z2751,Z2751⟩⟩,⟨⟨Z496,Z3756,Z7814,Z496⟩,⟨Z1410,(R Z5090 u86 86),Z1410,Z1410⟩,⟨Z2249,Z6040,Z2249,Z2249⟩,⟨(R u124 Z2976 124),Z6700,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4100,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5320 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2365 109),Z6208,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6970,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7376,Z88⟩,⟨Z941,(R (R Z4520 u32 32) u96 96),Z941,Z941⟩,⟨Z1956,(R (R Z5602 u32 32) u96 96),Z1956,Z1956⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3635,Z7608,(R u39 Z315 39)⟩,⟨Z1322,(R Z4954 u86 86),Z1322,Z1322⟩,⟨Z2162,Z5868,Z2162,Z2162⟩,⟨(R u39 Z2806 39),Z6603,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z518,Z3799,Z518,Z518⟩,⟨(R u29 Z1473 29),Z5129,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,Z6090,Z2281,Z2281⟩,⟨Z3015,Z6758,Z3015,Z3015⟩⟩,⟨⟨Z615,(R (R Z4209 u32 32) u96 96),Z615,Z615⟩,⟨Z1755,(R Z5361 u84 84),Z1755,Z1755⟩,⟨(R u109 Z2420 109),Z6252,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,Z7084,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,Z7517,(R u65 Z126 65)⟩,⟨Z992,(R (R Z4552 u32 32) u96 96),Z992,Z992⟩,⟨(R u39 Z1983 39),(R (R Z5662 u32 32) u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2604 113),Z6508,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3682,Z7714,(R u72 Z392 72)⟩,⟨Z1350,(R (R Z5003 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R u120 Z2880 120),Z6636,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z546,Z3856,Z546,Z546⟩,⟨(R u93 Z1494 93),Z5158,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3035 124),Z6817,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z715,(R (R Z4275 u36 36) u84 84),Z715,Z715⟩,⟨(R Z1817 u103 103),(R Z5385 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2478,Z6288,Z2478,Z2478⟩,⟨Z3256,Z7122,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7207,(R u65 Z27 65)⟩,⟨(R u16 Z778 16),(R Z4350 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1864,(R (R (R (R Z5454 u32 32) u36 36) u86 86) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3538,Z7546,(R Z191 u84 84)⟩,⟨(R Z1119 u24 24),Z4707,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z5733 u32 32) u96 96),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2681,Z6548,Z2681,Z2681⟩⟩,⟨⟨Z475,Z3724,Z7778,Z475⟩,⟨Z1391,Z5056,Z1391,Z1391⟩,⟨Z2232,Z6012,Z2232,Z2232⟩,⟨Z2956,Z6676,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z571 16),Z3889,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1567 29),(R (R Z5262 u32 32) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),Z6182,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3094 124),Z6887,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,Z7268,(R u1 Z45 1)⟩,⟨Z883,(R Z4474 u36 36),Z883,Z883⟩,⟨Z1931,(R (R (R Z5535 u32 32) u87 87) u96 96),Z1931,Z1931⟩,⟨(R u49 Z2527 49),Z6408,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3585,Z7580,Z267⟩,⟨(R u93 Z1281 93),Z4936,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2139,(R Z5772 u36 36),Z2139,Z2139⟩,⟨(R Z2757 u56 56),Z6579,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,Z3761,Z7827,Z500⟩,⟨Z1415,(R Z5095 u86 86),Z1415,Z1415⟩,⟨(R (R Z2267 u36 36) u60 60),Z6062,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z2984 124),Z6708,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,⟨Z1729,(R (R Z5335 u84 84) u87 87),Z1729,Z1729⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6214,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7009,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z7492,(R u1 Z92 1)⟩,⟨Z953,(R (R Z4530 u32 32) u96 96),Z953,Z953⟩,⟨Z1963,(R Z5608 u36 36),Z1963,Z1963⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨(R u39 Z320 39),Z3642,Z7617,(R u39 Z320 39)⟩,⟨Z1329,(R (R (R Z4968 u32 32) u87 87) u96 96),Z1329,Z1329⟩,⟨Z2172,Z5938,Z2172,Z2172⟩,⟨(R (R Z2839 u87 87) u103 103),Z6610,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z528,Z3810,Z528,Z528⟩,⟨(R u29 Z1481 29),(R (R (R Z5138 u32 32) u36 36) u96 96),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 Z2285 124),Z6098,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3021 u60 60),Z6795,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4219,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1761,(R (R (R Z5367 u32 32) u84 84) u96 96),Z1761,Z1761⟩,⟨Z2435,Z6263,Z2435,Z2435⟩,⟨Z3207,Z7088,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z7523,(R u65 Z130 65)⟩,⟨Z999,Z4595,Z999,Z999⟩,⟨(R u39 Z1989 39),Z5678,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2614 113),Z6516,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3688,Z7723,Z406⟩,⟨Z1356,(R (R Z5010 u32 32) u96 96),Z1356,Z1356⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6648,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5164,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6140,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6834,Z3051,Z3051⟩⟩,⟨⟨(R Z721 u80 80),(R Z4288 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1848,(R Z5398 u84 84),Z1848,Z1848⟩,⟨(R Z2485 u80 80),Z6349,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3261,Z7140,Z3261,Z3261⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37994 ok37994)
