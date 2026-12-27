import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s14085 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 101163660542008) (lf 1138821) (lf 1138821)) (lf 1441187619047702584) (lf 3490125) (lf 7822284264148849655836)) (node (lf 1187977) (lf 990904631520952460) (lf 107212853395484) (lf 1008905279020367918)) (node (lf 125906229436549) (lf 680011) (lf 7084324422609508073488) (lf 8265096220299510841420)) (node (lf 93091568025198314593337364) (lf 16443449529) (lf 864774695634190360) (lf 9932996628))) (node (node (node (lf 13221666949) (lf 118754504278096) (lf 13221666949) (lf 13221666949)) (lf 125907840344261) (lf 3490135) (lf 1008898681950552104)) (node (lf 117108525703317) (lf 12396644407632368042000) (lf 107214463729710) (lf 116554004594734)) (node (lf 57728185999397) (lf 761933) (lf 7822230214356251344912) (lf 6789140484234552836104)) (node (lf 31339772813337) (lf 3408153) (lf 7527136356769936703512) (lf 107764488110136))) (node (node (lf 1400971) (lf 44535120453641) (lf 3309941) (lf 8265096200508301541416)) (node (lf 1261056275853246472) (lf 9003002018649834406084) (lf 109964249710664) (lf 8265060178308352278580)) (node (lf 11611234445) (lf 12986944728738600517712) (lf 900799096083251216) (lf 882780300735184904)) (node (lf 499755) (lf 3359023) (lf 7084306414808068325404) (lf 884816))) (node (node (lf 6346382602072256233604) (lf 110514207752328) (lf 878300893047848976) (lf 7527136367765052981292)) (node (lf 103364630315148) (lf 53332287332377) (lf 6198808649475800924176) (lf 123151745466422)) (node (lf 1581201) (lf 7852564517) (lf 8264843990133075312664) (lf 91268860657676)) (node (lf 4094074909) (lf 3359035) (lf 900805692213280796) (lf 828753598149492774)))) (node (node (node (node (lf 1335435) (lf 891820486949388356) (lf 1335435) (lf 1335435)) (lf 1441222253865320504) (lf 3440975) (lf 900805693153017884)) (node (lf 1466515) (lf 120960037978252) (lf 92369915854888) (lf 5771804718)) (node (lf 8412526040113556504708) (lf 1810643) (lf 810727101253926928) (lf 134148204101659)) (node (lf 9002857885867424759972) (lf 1711438234393477180) (lf 7084360455804573614104) (lf 6789149498030877360148))) (node (node (lf 40133852274697) (lf 125907840311429) (lf 3539291) (lf 918826688061030440)) (node (lf 99516339626117) (lf 116562394103954) (lf 107214464008244) (lf 918833285130797108)) (node (lf 828755251310133384) (lf 15101305037) (lf 900799095143579664) (lf 9002749773083725561864)) (node (lf 35737953542185) (lf 3391773) (lf 7527172385566955733016) (lf 108864805060676))) (node (node (lf 42333143965709) (lf 48933703852101) (lf 3375485) (lf 918828887084220460)) (node (lf 12416393365) (lf 9003002017000365523092) (lf 1008918477656555596) (lf 954868679756480566)) (node (lf 1360121175480811558) (lf 12987084341976316444752) (lf 8265060158517142978576) (lf 891787501600555016)) (node (lf 352283) (lf 3506479) (lf 756690505076899868) (lf 16375611508))) (node (node (lf 7527046286980775231620) (lf 1663051) (lf 918841536031588368) (lf 7822320301741961707564)) (node (lf 990895282651824268) (lf 15101272277) (lf 7822122127965194256400) (lf 8265042170506912530496)) (node (lf 12148170899) (lf 134155788124324) (lf 7379454317788934766616) (lf 9396092940)) (node (lf 499741) (lf 3522875) (lf 7084360458003596869660) (lf 972868786225610790)))) (node (node (node (node (lf 873787397950750852) (lf 972886377069412422) (lf 873787397950750852) (lf 873787397950750852)) (lf 1614019) (lf 3244369) (lf 8265060165114212745244)) (node (lf 46731190542357) (lf 5436448841) (lf 954870334661230632) (lf 954868679756480558)) (node (lf 1384489) (lf 1810525) (lf 918813493921431568) (lf 91268592222216)) (node (lf 11437260579666835947558) (lf 3449251) (lf 8264952076524132401176) (lf 101166076067876))) (node (node (lf 110511187435657) (lf 13423403202) (lf 3473761) (lf 7822284270745919422504)) (node (lf 7822230220957885309074) (lf 64327403610133) (lf 123158389325878) (lf 7822284277342989189172)) (node (lf 59926403964941) (lf 14832738461) (lf 1008885487811084304) (lf 747672312182259720)) (node (lf 106115288703129) (lf 3522845) (lf 918817892639277080) (lf 13154222148))) (node (node (lf 112710479093899) (lf 48933166948361) (lf 3473789) (lf 7084360466799689891884)) (node (lf 14564139161) (lf 1540282755513507910) (lf 123158389325910) (lf 954873077803057206)) (node (lf 12953428137) (lf 1843416) (lf 6198808653873847435288) (lf 74775381278728)) (node (lf 1466539) (lf 3424565) (lf 7379472334386467536924) (lf 747687705345048612))) (node (node (lf 1187857) (lf 1679437) (lf 878307490654584856) (lf 8265060173910305767468)) (node (lf 1400995) (lf 14564368537) (lf 756683905859649552) (lf 954868679890862144)) (node (lf 31339638579221) (lf 7852433461) (lf 774702702415675416) (lf 828739304498331660)) (node (lf 12685058221) (lf 3473729) (lf 8264952078723155656732) (lf 1098969576328986662)))) (node (node (node (node (lf 9463472261) (lf 972886379753832518) (lf 9463472261) (lf 9463472261)) (lf 46734412161093) (lf 3539285) (lf 7822194198753371848744)) (node (lf 99516071190675) (lf 5436416017) (lf 878307491996762156) (lf 1008916274136809518)) (node (lf 31338833174537) (lf 6510321693) (lf 810727101388193808) (lf 9127460872)) (node (lf 1396149973103861798) (lf 3408145) (lf 954846689523843096) (lf 101166210285606))) (node (node (lf 900803498022609028) (lf 57729259987013) (lf 3211625) (lf 8265042157312772997160)) (node (lf 1253523) (lf 119311307530389) (lf 107215269314624) (lf 900818887292551220)) (node (lf 11068532865973856059404) (lf 778327) (lf 864770299064221712) (lf 828737105475076104)) (node (lf 12953526425) (lf 3391789) (lf 6346436651858344083484) (lf 118760544075846))) (node (node (lf 112711552868493) (lf 57729796874249) (lf 878285499884830736) (lf 954857684640120876)) (node (lf 10478020865789331144716) (lf 48934106603545) (lf 684626311821590544) (lf 112155958018102)) (node (lf 1417361) (lf 15302410402) (lf 702645108377616408) (lf 74774039298056)) (node (lf 4362575917) (lf 3408183) (lf 8264916049926136627228) (lf 90167202086948))) (node (node (lf 149538950225928) (lf 59928551661581) (lf 878294296783290396) (lf 98959670804526)) (node (lf 88255274414891845003001860) (lf 14564270233) (lf 756683908007133200) (lf 918844280918343752)) (node (lf 64325255864341) (lf 16443416757) (lf 7822194189957278826520) (lf 90169885884436)) (node (lf 4362592311) (lf 3195205) (lf 954848888547098652) (lf 891813888269008952))))) (node (node (node (node (node (lf 1204357) (lf 891820483728162884) (lf 1204357) (lf 1204357)) (lf 11806492703664705601592) (lf 3539277) (lf 864776896133988380)) (node (lf 9731940489) (lf 112713499443340) (lf 1008895937198424092) (lf 109955995058222)) (node (lf 6641602578041397330052) (lf 679963) (lf 7822194185559232315408) (lf 11140382747)) (node (lf 101716973740197) (lf 16376332472) (lf 918817891967942680) (lf 134150351650836))) (node (node (node (lf 13221798021) (lf 118755846455376) (lf 13221798021) (lf 13221798021)) (lf 125908377215173) (lf 3539287) (lf 7084360464600666636328)) (node (lf 99516071190661) (lf 1728595) (lf 13086670894) (lf 1008922871206674478)) (node (lf 57727112224777) (lf 6241755165) (lf 810727103535677456) (lf 7969732104954111623176)) (node (lf 35737953558569) (lf 3424537) (lf 7822284261949826400280) (lf 108863999754296))) (node (node (lf 1663115) (lf 57730333745223) (lf 3252619) (lf 1008898681950879784)) (node (lf 1261056277933662228) (lf 8117540287063797563540) (lf 1008916280780783688) (lf 1008905279020646452)) (node (lf 12684992653) (lf 12987084341976450695256) (lf 8265042144118633463824) (lf 891787498379329544)) (node (lf 516147) (lf 3408175) (lf 7379454319987958022172) (lf 1048656))) (node (node (lf 7526974222789667537028) (lf 972888033719779464) (lf 107212047826960) (lf 7822284272944942678060)) (node (lf 120956816359564) (lf 48933972287513) (lf 6346382602065745772560) (lf 7527172407557188288576)) (node (lf 105564660367504) (lf 16443547845) (lf 6346436649659320827928) (lf 101164465455116)) (node (lf 499765) (lf 3391803) (lf 918820090991198236) (lf 9002839861568947552294)))) (node (node (node (node (lf 1597579) (lf 972885277557784644) (lf 1597579) (lf 1597579)) (lf 1441222253865304120) (lf 3457359) (lf 8265042150715703230492)) (node (lf 1728659) (lf 6376005703) (lf 864783498371137576) (lf 123151745204270)) (node (lf 30239724216359) (lf 1810635) (lf 79168461455376) (lf 76974940848136)) (node (lf 9002857885867424759956) (lf 1711431637323710524) (lf 7379508360984463310872) (lf 828743702276407316))) (node (node (lf 40134926016521) (lf 7822338331541218279556) (lf 3375457) (lf 1008898681950617640)) (node (lf 117110136348821) (lf 1744981) (lf 1008905283517022260) (lf 1008905279020384308)) (node (lf 3154485291) (lf 15101304989) (lf 918813493921497104) (lf 6789149491433807593480)) (node (lf 35737953542169) (lf 3440925) (lf 7822320290746845429784) (lf 13153992772))) (node (node (lf 42334217707533) (lf 57729796874309) (lf 3391869) (lf 954857684640055340)) (node (lf 14563877013) (lf 9003002018649834291348) (lf 1008918479804039244) (lf 105558888153142)) (node (lf 166029410254886) (lf 15101296856) (lf 954842291611795472) (lf 972852292208951304)) (node (lf 11584834534455200006170) (lf 3522863) (lf 8264898035527627112476) (lf 6789149506826970382372))) (node (node (lf 7527046286980976582788) (lf 630859) (lf 954870333050617872) (lf 8265042159511796252716)) (node (lf 303139) (lf 123709622493337) (lf 702640712478588944) (lf 7822338327135587500096)) (node (lf 98968060313746) (lf 1621353597059760200) (lf 8264898033328603856920) (lf 9396125708)) (node (lf 12953559221) (lf 3375425) (lf 7379508363183486566428) (lf 9002983976757023670310)))) (node (node (node (node (lf 1409392645) (lf 108858631127110) (lf 1409392645) (lf 1409392645)) (lf 1630403) (lf 3375445) (lf 1008892084881113116)) (node (lf 46732801155093) (lf 6510223437) (lf 107213658701864) (lf 105558888153134)) (node (lf 31338833174565) (lf 6510321749) (lf 954842291477266448) (lf 101164197019656)) (node (lf 11437260579666835947558) (lf 3482023) (lf 864774695634255896) (lf 11006509092))) (node (node (lf 110512261177481) (lf 1630402) (lf 3490145) (lf 864783493203755048)) (node (lf 7822230218758660702340) (lf 64327135043605) (lf 900827140743299136) (lf 864790090273521716)) (node (lf 11068316684945203691532) (lf 1008927826794610844) (lf 7379562399781945344016) (lf 9002758780282980319240)) (node (lf 12953526453) (lf 3260709) (lf 8265060162915189489688) (lf 134153572876356))) (node (node (lf 86321394720901) (lf 57729259970569) (lf 3506557) (lf 7822230229749414133804)) (node (lf 972878684850651272) (lf 1777753) (lf 6198790635077291409424) (lf 109956934729782)) (node (lf 1417385) (lf 942183) (lf 6346382606463792283672) (lf 972852293282758664)) (node (lf 12617924778) (lf 3506485) (lf 7527046286976412385308) (lf 9002758795676143108132))) (node (node (lf 44531361882121) (lf 59928820162629) (lf 900827138058944536) (lf 954857684774584364)) (node (lf 1466531) (lf 15101272265) (lf 7084306408210998558736) (lf 8265096213702441074752)) (node (lf 29140480991253) (lf 13724904574675183108148) (lf 7084324427007554584600) (lf 882782501369053196)) (node (lf 12685058205) (lf 3506497) (lf 864776894657511452) (lf 91268055892006)))) (node (node (node (node (lf 13221568645) (lf 108860241936454) (lf 13221568645) (lf 13221568645)) (lf 97926681079912863791333380) (lf 3359063) (lf 774711500656181288)) (node (lf 117108257235091) (lf 6510223377) (lf 900827139401121836) (lf 954875276826345518)) (node (lf 57728185999399) (lf 6241820749) (lf 7084360451406527102992) (lf 9127657480)) (node (lf 1515577) (lf 3457297) (lf 83568655515672) (lf 11140923430))) (node (node (lf 900812294115631236) (lf 40136939708425) (lf 3285391) (lf 7822338313941447966760)) (node (lf 1245330) (lf 121510599237781) (lf 1008913531800387648) (lf 8265042163909842763828)) (node (lf 90673421238057828838834188) (lf 1843297) (lf 8265006115321614434320) (lf 7305793433487435923464)) (node (lf 12416524441) (lf 3440941) (lf 756690502392545308) (lf 13288407110))) (node (node (lf 95118293049477) (lf 57730333745161) (lf 878287698908119056) (lf 94563771793452)) (node (lf 10478164998020038606868) (lf 53332287348809) (lf 7379382255796850196496) (lf 1008918473160097846)) (node (lf 12953395345) (lf 7047258181) (lf 7084252369413516525592) (lf 1098953083654569992)) (node (lf 4362575901) (lf 3424567) (lf 810733698323693596) (lf 1098968476817358884))) (node (node (lf 1225023080250834952) (lf 100344827939109294114947140) (lf 878307490923020316) (lf 864790088797028398)) (node (lf 99517413531813) (lf 1008925627771322520) (lf 8264898028930557345808) (lf 8265060189303468556360)) (node (lf 64324987297813) (lf 2007257) (lf 8264916047727113371672) (lf 101165002326036)) (node (lf 4362592303) (lf 3227973) (lf 1008892084880850972) (lf 891813889879621688))))) (node (node (node (node (node (lf 1597573) (lf 7969885260326791331908) (lf 1597573) (lf 1597573)) (lf 11806492703664705601592) (lf 3359055) (lf 8265006121918684200988)) (node (lf 1220755) (lf 120960038027404) (lf 1008913529384468508) (lf 112155286749230)) (node (lf 8412490009117514285188) (lf 614427) (lf 774698306516647952) (lf 1048603)) (node (lf 101716973740181) (lf 8658002029) (lf 83568655450136) (lf 9933160468))) (node (node (node (lf 1122313) (lf 7248609360) (lf 1122313) (lf 1122313)) (lf 125908377247941) (lf 3359067) (lf 7527082322370501181480)) (node (lf 117108257235077) (lf 5839167571) (lf 123158389325870) (lf 123151745466414)) (node (lf 57728185999369) (lf 761885) (lf 8264952072126085890064) (lf 738665112659066888)) (node (lf 35737953558553) (lf 3522841) (lf 864774697110732824) (lf 12348883000))) (node (node (lf 1155085) (lf 48933166964745) (lf 3449251) (lf 810742494416715820)) (node (lf 1261056277933662216) (lf 9003002018649834406036) (lf 954875284275494988) (lf 900825483422728246)) (node (lf 846771849111306380) (lf 12987084341976450695248) (lf 7822338300747308433424) (lf 7969885227341442498568)) (node (lf 516139) (lf 3440943) (lf 7527028272577902870556) (lf 14496563288))) (node (node (lf 7527046280383705464964) (lf 118760746303624) (lf 878307490117713936) (lf 864785692227010604)) (node (lf 120958896808084) (lf 53332287234073) (lf 702640709794234384) (lf 7822320312737077985344)) (node (lf 1466419) (lf 16443547813) (lf 756688303369289752) (lf 107761535320076)) (node (lf 4094009373) (lf 3440955) (lf 954848888547033116) (lf 91266445082662)))) (node (node (node (node (lf 1335443) (lf 107759119499332) (lf 1335443) (lf 1335443)) (lf 12953551032) (lf 3490127) (lf 7822338307344378200092)) (node (lf 1220629) (lf 183624750727242) (lf 878307491728326696) (lf 900825483422728238)) (node (lf 11275657378) (lf 1728715) (lf 864770297587679248) (lf 630578719991365640)) (node (lf 9002839869819446395028) (lf 8657838145) (lf 7527082313574408159256) (lf 891794098670321684))) (node (node (lf 40134926082057) (lf 8412670172895966150788) (lf 3408225) (lf 7379562412976084877352)) (node (lf 6641530511650192507012) (lf 64327403610181) (lf 1008913530995081268) (lf 7379562419573154644020)) (node (lf 11611234443) (lf 14832804045) (lf 954842291477331984) (lf 7969741112153366380552)) (node (lf 31339638497305) (lf 3473693) (lf 8265042148516679974936) (lf 118760409858116))) (node (node (lf 42334217805837) (lf 44535120437257) (lf 3416479) (lf 94563771727916)) (node (lf 12416393353) (lf 12617996333166656897094) (lf 116561319477332) (lf 1008911876090232886)) (node (lf 166030416928810) (lf 15101296856) (lf 8265096187314162008080) (lf 74773770665992)) (node (lf 1548467) (lf 3375413) (lf 774704900902060060) (lf 7969741127546529169444))) (node (node (lf 1187979) (lf 13758980235) (lf 107212048089104) (lf 7822338316140471222316)) (node (lf 1351843) (lf 14564368585) (lf 8264843985735028801552) (lf 918839882871832640)) (node (lf 1482805) (lf 7315497005) (lf 774702701878804504) (lf 9396289548)) (node (lf 12953559213) (lf 3408193) (lf 7527082315773431414812) (lf 972868787567788070)))) (node (node (node (node (lf 4630683653) (lf 108860241739846) (lf 4630683653) (lf 4630683653)) (lf 1663171) (lf 3424597) (lf 6641602578033813061672)) (node (lf 46732801187861) (lf 5436448785) (lf 1008898686447255592) (lf 1008911876090232878)) (node (lf 22542605918217) (lf 6510321741) (lf 79170608939024) (lf 107761266884616)) (node (lf 1396149973103861810) (lf 3514795) (lf 900803493190090776) (lf 11006705700))) (node (node (lf 110512261243017) (lf 44535120453701) (lf 3514795) (lf 8265006128515753967656)) (node (lf 7822230220957683957892) (lf 102762089264516544363790356) (lf 918841539252813888) (lf 8265006135112823734324)) (node (lf 11068532865973856059428) (lf 6510338135) (lf 7527136352371890192400) (lf 747672313524437000)) (node (lf 12416622761) (lf 3457321) (lf 954846689658306584) (lf 13154385988))) (node (node (lf 95118293082253) (lf 57730333810761) (lf 3539325) (lf 8264952087519248678956)) (node (lf 237595) (lf 53332287348821) (lf 6346364587667236257808) (lf 1008916274136809526)) (node (lf 12953428113) (lf 1876163) (lf 702645107840745496) (lf 972852293551194120)) (node (lf 1548349) (lf 3522869) (lf 7822194192156302082076) (lf 828752498369429540))) (node (node (lf 1225023080250834952) (lf 44535388872717) (lf 918841536568459288) (lf 8265096202707324796972)) (node (lf 1351717) (lf 123709622395033) (lf 7379454313390888255504) (lf 1008911876090413120)) (node (lf 64324987412501) (lf 16443547861) (lf 7379472332187444281368) (lf 76973062357004)) (node (lf 12684992669) (lf 3522881) (lf 900805692213346332) (lf 91268055924774)))) (node (node (node (node (lf 10000375941) (lf 1098987169320435782) (lf 10000375941) (lf 10000375941)) (lf 97926681115941660810297348) (lf 3424599) (lf 8264916056523206393896)) (node (lf 86321931657349) (lf 44535388905489) (lf 1008900885470511148) (lf 112155958018094)) (node (lf 57727112241161) (lf 761941) (lf 7379508356586416799760) (lf 9127854088)) (node (lf 35737953558581) (lf 3490065) (lf 1008889885857595416) (lf 134151559610406))) (node (node (lf 900812294652502148) (lf 48933703852103) (lf 3482023) (lf 918826688732299304)) (node (lf 1253401) (lf 134704738771141) (lf 918844288233209928) (lf 7822338320538517733428)) (node (lf 11068532865973856010252) (lf 70925010280529) (lf 7527172381168909221904) (lf 882780299124572168)) (node (lf 864792845361676440) (lf 3457325) (lf 6641584557038233780252) (lf 13288603718))) (node (node (lf 112710479093893) (lf 118760746303684) (lf 878294295977984016) (lf 1008900880973873196)) (node (lf 10478164998020038606860) (lf 53332287348761) (lf 684626313969074192) (lf 116554004594742)) (node (lf 1581225) (lf 7315693637) (lf 7379400274593406222360) (lf 74775381475336)) (node (lf 532541) (lf 3473719) (lf 85765531222044) (lf 828753596270444582))) (node (node (lf 9731940489) (lf 100344827939109294114947084) (lf 900827138327379996) (lf 900818886352863278)) (node (lf 125906229469349) (lf 778333) (lf 774698303832293392) (lf 8265096218100487585864)) (node (lf 93089501971846011145191444) (lf 2007225) (lf 810731499300438040) (lf 107762072190996)) (node (lf 4228309039) (lf 3293509) (lf 7379562406379015110684) (lf 101162049732664))))) (node (node (node (node (node (lf 1204363) (lf 891820485338775620) (lf 1204363) (lf 1204363)) (lf 1441222253865320508) (lf 3408207) (lf 7822320292945868685340)) (node (lf 12013707411) (lf 990904631520952460) (lf 774711505823563816) (lf 116553870131246)) (node (lf 8412526037914533249156) (lf 12765570287955020955674) (lf 8264916043329066860560) (lf 101162317971483)) (node (lf 103916265447573) (lf 1711438234930348092) (lf 1008889885857529880) (lf 6789140490831622602772))) (node (node (node (lf 22541666230281) (lf 118754504409176) (lf 22541666230281) (lf 22541666230281)) (lf 117111747289221) (lf 3490139) (lf 8264952085320225423400)) (node (lf 117110136316053) (lf 7718232147) (lf 878307492533633076) (lf 864790088797044788)) (node (lf 10920724715757726105608) (lf 15101305045) (lf 864770297587744784) (lf 738665112927502344)) (node (lf 31339772715033) (lf 3375389) (lf 8265006119719660945432) (lf 12349079608))) (node (node (lf 24740957921293) (lf 57729259986953) (lf 3219847) (lf 94561624244268)) (node (lf 10330573028832560971784) (lf 9002984002601856041108) (lf 112163272966220) (lf 918839882200645686)) (node (lf 1360121175480811558) (lf 12987084341976450662480) (lf 918813494592765968) (lf 891787499989942280)) (node (lf 417835) (lf 3457327) (lf 7822176177757792567324) (lf 1048680))) (node (node (lf 7527046286980976582794) (lf 118760746287240) (lf 900827137522073616) (lf 8265006130714777223212)) (node (lf 120958896808076) (lf 123709622493385) (lf 702640710331105296) (lf 900825484362317888)) (node (lf 3691421747) (lf 15369543845) (lf 7084306412609045069848) (lf 9395896332)) (node (lf 499757) (lf 3473723) (lf 1008892084880785436) (lf 972868785957175334)))) (node (node (node (node (lf 1597587) (lf 972885278631592004) (lf 1597587) (lf 1597587)) (lf 565315) (lf 3539279) (lf 918820091662532636)) (node (lf 29139004497941) (lf 183624750727238) (lf 918841537642201128) (lf 918839882200645678)) (node (lf 1368226) (lf 14765670602) (lf 900799095143514128) (lf 90169080578056)) (node (lf 9002857885867424645268) (lf 3318163) (lf 810731501582188568) (lf 91270471270436))) (node (node (lf 84122371432581) (lf 5839069255) (lf 3440993) (lf 7527136365566029725736)) (node (lf 7822122132367603810436) (lf 48933972254741) (lf 107215269134390) (lf 7527136372163099492404)) (node (lf 94569476931722) (lf 14832803997) (lf 79170609004560) (lf 747672311913824264)) (node (lf 35737953443865) (lf 3490077) (lf 7822338305145354944536) (lf 13154189380))) (node (node (lf 86321394720907) (lf 57730333745221) (lf 3441021) (lf 1008900880973807660)) (node (lf 14563877001) (lf 1540282755513507922) (lf 1008922877850550356) (lf 918844280247222326)) (node (lf 166030416928806) (lf 1843420) (lf 1008885487811346448) (lf 74774039101448)) (node (lf 1548459) (lf 3391797) (lf 7084324429206577840156) (lf 747687705076613156))) (node (node (lf 1179786) (lf 112163810721930) (lf 1008913528579162128) (lf 918828887755554860)) (node (lf 1368227) (lf 119311307448473) (lf 6641584550441164013584) (lf 8265060184905422045248)) (node (lf 31339638579237) (lf 2007157) (lf 6641602569237720039448) (lf 6789149493632830849036)) (node (lf 12953559197) (lf 3440961) (lf 810733700605444124) (lf 91266713714726)))) (node (node (node (node (lf 4630814725) (lf 972886378143219782) (lf 4630814725) (lf 4630814725)) (lf 1728707) (lf 3490133) (lf 7527046293573482151976)) (node (lf 86321931657363) (lf 6510223433) (lf 1008913530189774888) (lf 954873077803057198)) (node (lf 57727112241189) (lf 794717) (lf 1008885487811018768) (lf 108860778528776)) (node (lf 1396146674501828646) (lf 3547567) (lf 918817891968008216) (lf 11006902308))) (node (node (lf 756688309946753156) (lf 48933166964805) (lf 3539297) (lf 7822320299542938452008)) (node (lf 7822230220957885309060) (lf 102762974726248130400632852) (lf 954870336271843392) (lf 7822320306140008218676)) (node (lf 11068532857727317475340) (lf 794719) (lf 7822284257551779889168) (lf 828737105206640648)) (node (lf 12416622745) (lf 3375405) (lf 1008889885857857560) (lf 13288210502))) (node (node (lf 112710479126669) (lf 48933703852041) (lf 3383707) (lf 900814488306368556)) (node (lf 1286173) (lf 48934106603593) (lf 684626311284719632) (lf 954875276826345526)) (node (lf 1581229) (lf 1597603) (lf 6641530511643681980440) (lf 972852294893371400)) (node (lf 4362575925) (lf 3359031) (lf 774704903586414620) (lf 972867686445547556))) (node (node (lf 149538950225932) (lf 59928820162573) (lf 1008913529116033048) (lf 1008900880974135340)) (node (lf 29140078370853) (lf 15101272217) (lf 7822176171160722800656) (lf 7822338331533634011208)) (node (lf 31339638464533) (lf 16443547829) (lf 7527046284777389129752) (lf 76974404534284)) (node (lf 864795044384964764) (lf 3547567) (lf 918820090991263772) (lf 882806689014251576)))) (node (node (node (node (lf 11074117765) (lf 118754235842640) (lf 11074117765) (lf 11074117765)) (lf 117111747322053) (lf 3473751) (lf 918826688060964904)) (node (lf 99516339658901) (lf 53331750395921) (lf 1008913530458210348) (lf 1008918473160097838)) (node (lf 31338833158153) (lf 6241820701) (lf 7527082309176361648144) (lf 6125057697579801018376)) (node (lf 31339772813353) (lf 3522833) (lf 7379562404179991855128) (lf 11141120038))) (node (node (lf 1155211) (lf 57729796874311) (lf 3277173) (lf 8265060171711282511912)) (node (lf 31337759285257) (lf 119311307415701) (lf 954873085252239432) (lf 918833285802065972)) (node (lf 11611234469) (lf 106390194929471084095537232) (lf 7822320286348798918672) (lf 7969876220142187741192)) (node (lf 516157) (lf 3506477) (lf 756690502929416220) (lf 852048))) (node (node (lf 112711552966797) (lf 972888033719779464) (lf 878296495001272336) (lf 7379562415175108132908)) (node (lf 85837127663780156267462668) (lf 53332287332425) (lf 8264825971336519286800) (lf 1008922871206674486)) (node (lf 1384593) (lf 7852564549) (lf 7526974227183351070744) (lf 7305577262904345001996)) (node (lf 4094074925) (lf 3506487) (lf 864776894657445916) (lf 828753597881057318))) (node (node (lf 1187981) (lf 120960038027460) (lf 954870333855924252) (lf 918833285130780718)) (node (lf 125906229502117) (lf 761931) (lf 6641602564839673528336) (lf 954875276960628812)) (node (lf 93091568025198314593337380) (lf 1777849) (lf 83566507966488) (lf 118757188632596)) (node (lf 1581121) (lf 3457357) (lf 7527136358968959959068) (lf 101162318364728))))))
set_option maxRecDepth 524288 in
private def p14085 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf5c46742ef85de227a467c1930293071c0a448cd83f61a02465c3f5040d23260f9886e918f0c3413f40a7814e0b1a451c325114523160258138916f05341e083ea916b07cc07248ad83ba22d21ffc1e507fd0ff600083fc81570cbc055431b866a0c6a443c293115921ce0f088728647079419141c383d2070a107c31d110d005600a820e8717079c1c540e783ea039a437c32f10dd0c2e011830a8213008c0844323864622da461c323043a22da175c2eb069923061918205108a22da45fc31d012207a406d434b86520d2a45ec1d904010b1618f88a283330c8c0cc40ab81560de416243e780aa224a1c7c33506320d0a18dc2d510810c1e135831b060d070e19280dc8333012406e41978332070c0cb414382860e3a10dc3e7043511b619281e9071111ae23682d508d522ee02684fc917300cc13048b7809a03721ffc293062a013406e83ff115922d61c68317040506460fc8191040a22ce1ed83ee91630c6443948af8422085413f48ad862a09f2455c319114522a614d83370632228c453c40b068922961cf8436827b01740744137827a070409b48a383ca011c06e48a1901a1d3411d8812856f0a9416c82b68fb3027c0c647d183b22282393c7270fb204743e841878142061a449c1f31125216618a887510b12286095813887cb0a941f2489f81420b0a44ec05701c5226e1b88180913306e4428489783d606c4106489587a205fa449c09f01c10f2e0a683cb0519115e0f2845706e20ec422a838a826b0b2c1db8134912306cc10641478216051a0b9c17301bd223e194834e90a307bc1064411878205321e9c05710a10f360c083cd07a60b2c2088303056d22360b380f702fd0e2e1b683210715222e190885887770f441dd484b86e2212a13ec26b04f92226195834e910f078c1b8838688330bdc1a8439783020e5c20c488583ba0e741c342038406220e41e838884f7110c13d484b83c6212c1c3488187aa0a3243fc10b032521f602a80e090f709ac1464879829e21de1e383dc90eb114c20b833e84df059c085826f078e0522439c08f01b5212e425818090df02ac072485786560fea41ac1670595115e0ef831b009a113604a80de888b0ba41f043cb8796103a1ffc3ff0759110e200845281cf015407343a187520e8221ec32b01cd021e04380f2887307f40958435825e0f0c0a6420f8566083a0b5c367004605aa09fc13f03a5016602c82828867033401e442986ce041a185c36702090a2604f81f306620392141c28306160a2215dc08510dd0ae615d82b886d70ef4137435f88720daa041c0190105083e1af820e87f707bc07243e787ce0fea213c29709f510960278010816f0c6405b4399871a215a0c7c1e5073103e6108818e81b7035406d40eb81d603e206ec0d501b9037e06a80de81b3035406c43f7833a20d21d8c3f707610e961fb83a4873f0fdc1cf43e3886a0f8a20bc4350865104621a8416881b10d42064401886a10021ffc43d07fd0ed621e83b4873710f41cd43d1888a0f42097c44d025d0f9622b83e487af115c1eb43e788861042183c429060d0f96212830687c7109c18341cb87ca072a137c3e7039504be1f181ca821303b408440f181e204ba116c21504dd041e0768106820b03b4082422b842208aa0b5c211045903ce079816a8553085c154410381da040a419c1e9106521c605c80108107020c01b486f80da0042436c0bb10d7001c037483b806e1016000806e87fb0cc441d421d908a0802107c20f04390f86193834a85730ae4187438f86be0acc1b942cb88ae0f840e542c7858e0c241654187865e038a0c2c187030a074a086c0ef0219050e1c783fc819303242024141828605040e941cd836a058a0c7c36306b106360c781cd031921a6050832f0589219e0ee81e70ca12196076801f0205218e17983509077001c028883a88a311441dec43d07792186095814c82130d9c08440b3810a02ca032c03f00c9217e423816b03a510fe045830e825b01bc096803f02890fa60e583f707d10f6e22283da887703c4096801087670ecc21d843e882b111420a485d83f6080a10dc20f043501ae04280ae80cf019c000806a90a7214c1a1485b83f6110242cc1e706da0e2242bc1dd062e0cd442ac34510a7081c223c433086a0fca05bc0d506860ac406d40b18162000c05b43a3888a0e8a220c1dd040d101604280ba871f0e3c2204231842608c2087c0ef021d029620284570855026e04d80a5002108ce109823286930be41a443d588ae10121cbc39707a90fe622383f88837115c20d440b875210b21c9c39308150ee622683b88843112c216441d886a10821c8c39108392146198884f83de039a416c331105921361e884450755212e1e88445089d21261d78452908f03c407981d2906b07e441a484587da0ea622683a8873b20f41014395872a0e721e7c44d079d210e10a8217061d210615282ce907f035419280da907b112c1f6483b81ce038c0f980b2907307ec0fc8682906f05340e38194906b059c0ca4833864a0e1a418c20307eb0e5c1fa43cb872e0f2a1e3c43d078d0f0622b83c0905f0214008444b889a112a416c05f03ea039a1d7c395075d0e6606a804701ba082e03b83a9089a0e62104c337068906fe10581bf041120ae06a831903b6036a1a4c03501a50d1e1a482fd068d20a60d281f90411) (q (ReplayFast.packedGroup 6 0x21261fa81be85df0cbc17742eb864e0baa408c1e1116109be0fe826e8fef076c3fb48058c5a0b6c319473f8f221c8439f824b0ea51fe60f280dc8b9f222c2e742df85be130416a84be85bf0b6c16f84cc8fef23fc06e47e79092222a3efc7f704761fe23ebc1db10a91f5604f80d284f309e43b347cf84c2084411083588f9b09e425e47cb83ca23023c8c791101e08ec40b4791848e094c402401f803e01923a5c74b0b460b74378474b85c20b542d2473783ca230a396c2f9036e034a392c68f0bbe0664286445188a21e42390c811103e091c3a5471f866a0d0a08fc11f0e4a1c8408b81230e3d1c9608f812502361c7a390c721023a1f2a08fc7250e5a044c08f871e8e5b1f7c08a87368e4b1f543e781190e491c8e3eb8723022e048c39647238e4604743e647d78fae1d4c08a87e69213106c484484783e605a6423816903a524160ee890511a521fe0fe887e92130cd416640e7865e039a432c323108a07421ddc30b10ca0a0a04dc2f10136034a0bec3bb02f923e646d81d291d3233442f44c9899218ac313819d0c690c360da830c85870cbc161405b80b621e604e80e08f1721ac079414183f221e2064c1ef041a236c0e988cd0282032407047898216052c43b81968f0f1e243c581170f0d236e04480f2889b078418f844c80bb0cc404e805c918f07740ce820f107b20f442e417190ee052a0b7c0d502de05c406f405f83ea017a255c19f095522ce3b188650f21038e1f581d080bb017407142b781260ada097c12b03be04ba0c0c1a1030121e60ce8878906b07f441a489f811a0b2244dc1e1011e1aac439484d83c21b34426873482ff059c0bf419182ce06740c84895834205f241fc6cd1092083a418c1ab11fe21ca1b5c1c51061072e1358295051904c609882ca82ef22540e540d9909a03620b8c17702e20dac099416f83be05ba0e6c1cd075507160f4883e82df0e9c1d682cb077a071c0b78132829f0094474414b829e07140a5483f8752112c41f8179106521e639583f68e6b025444d472b91660802388c37507051b360f0831f012a036a35ac1f9040910a605c80f28047008c21446ab87560f440be419382ce21e40c94695808a0a0a264c4c90d5606a436644c9833e068c35a448386ea0d62228c8f90f49100e08d873487fb07e4100413b88a204ea1d9c2f904c90e7e00c8282803f007400f818c86131c6c38881170e1d01ee03d8309036a01c446d8162861306cc03d41d183b2081a0e6c3a3018504f626484cb002104b64218331099501ee48483fd0612236c39581f302da01c41d9810f025a01ec19881cd090603f4094813d007101ee038812d00f604ac0fd814d03b20f0c1e383b907e223140e888bc80f7161c34f8699113e0a54025802908060e7c03d43b38612236c0b680710c9e15ec0ee812d03f619ac01483b307360fc4463820083a307442d943fd9212236c33386950e5601c413e86ef11c20ff2485c26b0795242639581f30419239e09588ee8273238c09c472b80e21cac4738605061221b2483c12b02650c0619c83d508360a3418082ce920b20f410348e78e56239c481c07110d9240641e883291cf236c0b680710612199c192812d11ce1ba213fc32d04fd03061d583a3018123be0f3838b08a22312397c8e302651cae0f5820c8e3f1cac38f81210e5d1e6647787130f3204743d248ff908a08121d0c3a1018d23ee18f88fa91fb0c7c0ed88fb8122036a47cc1170f3123de04882b691eb07a40cc48f383d220fa0f8c2390e8502a60f880a900b6038200cc019006d23c6154830e91df23bc08d81190e3523be3cd81250e2123b6090878e91d30b4c063484188ee06bc24b438985b22102190c32104ee0e221d9c29900f10dce1d9837291a707741c3440185f20e0a186c37701fa0632184c1b708010a1e184830d050d127642481c2890701c40b1405f80be234a211c22f0f6d100603888e111b605b409688e900e2238421188db11da120c200849c91db0ddc1c188ed01960632476c07101fa058a46dc07111b523ae1bb818c91d3193c34c85e7064a239e14c818e82930f5c1e0810b034605220c1c32503d2060c06d48e59116110c44f413d815204f2255c10b0f31060e4248832825b04b4255818310d91f463e888e3877a0eb2470c8df112505260a4887e91b7236446d418385f20e0c119818303e2058c01a826489071214241835883070ddc0c148df807e01ba46ec40d07e5236e0f8806f030600fc0a2c1f101fe051246cc04100dd100609584011145235e4228206913f0c841b6889e91a309b403741d1834a1b6a0e7c22111a106260e881cf0311235621f80ba8287050c00a449d893a127c1ac48c78cba06942bd416982d20042437c4b10346125a160c32d043e231c160440188220e9a13ec12b03ce0c841b6804b118a0efc200827c87fb07cc43783fd00dd234e19880e8839b07cc198884710860d62096c4ab025a0732211c1fb03f21a2a0c1c06f108e002c1ac413f8422084c12e412d83e204b40f88183027d001e00380ba874b0e9421148d184660972467c21f04fd233602080f0913f012c13ec29504f912ae35a81dd095612b44668681113e19540958411076e0fac45e88c50d82058c1ac86ab044206942c882f9006a099a462c36d1189227e35a88cd0d021aac0a986270216068c10083eb0782) (ReplayFast.packedGroup 6 0x3a401c403384be02ac0028033007a08dc242835b81560d1c176839c846f097c0198237010702340558477099e024c25681f30106038211bc00504be02ac019803d01d3023417682c28067097c0558477011a00cc261823701d212b40478093090a133c19783fb097606ac10b8211065e0b2408280e709960d6c1c087fe81d30fe412f80330986023407d848503e603a426588c9099e086407084cb042201541ad87b081f702ac23b808d000a084410b800b01ae0d1c0da83790592063419680fb099601a424f84b106b601340d2877084bf097c242835f092e057c1f343f982b612ea1aec4cf01260d72074c33100ae03a212fc71b015611dc0468211042e02fc12f83f9099e0cbc16482ed0986084c10883810fbd0fe60558477012612b41af8497017e06d43d243e7815611dc04782b08587084410b82c2873b02ac23b808d04220d1c04782c706f212b21afc71b015611dc1098211005a0984261425f8426084411b825f09850d7645a84ac820b0cc444e40ab8156033c1ae835f092e057c082435f822204343cc435d81a202aa082c0ab01a202ac06780ab05f2130c08284bb0962084c10882b1033a08ee38987a104761e8a082c0ab05f206e41aa800502c2055c0ae8497021a00ec082811e86b70db424f4353866e0a4c42c4347899e024423b42ef8e3a04543cf413f80160ad403740af83960f541d340ab80be0d4411b813f098612cc18b80ab08fa05840ab846709360a6c0c740ab846e017c09f88990965029e428845a80eb0db41ff405f86a208dc03a816d00be0e3426182b5056101d60538351095a0e3403a885b0941029e09f8351046e084410b84c3071a0acc23e8347062e0d7c25f807d885a112c107407580be0d4411b8211042e0fb4225807d00ea130c25682ef041e133a03ac07d07e6105c1f6844b00be085c18b88d306de21a403a8335099a083c254407580ea0d0a03ec2b3046e084c108825d08f9017e15983510422017c2428481062e0cd403e83ed07e6112c20b88d306860dbc16a80a708fd01f602f82b3046e11f4057847903ba0d740d186b480bf06dc00282170156027c1ad839d06de1f6406982891126017c03e806501f600ea03ac13f05bd017e0db821701560d6c1ce836f07f2009400287d906aa02bc08283e7013e017c18b8893008a01d419b835280eb0774218843707360fd41ae86b50346123c22e829f00e90d4e1088343068a0d4c235829f09890fe604f872c86b705b41a8823709860d6c158439d83ba08dc18b88d308a6115420b83f506ba1ad40d1835f015e124c248833505aa0d0a1afc4c105be1c7a1aec85b09450d6e01887d4869b08dc09f84b2868f0284161432986560d3211bc329068e084c11b82490f6d0d1e109821106521eac11e87a88653084419482130f710ca6194880b0472207a194c23f046a203a190c791048a096c128880685cf08dc1218740856b084c10882f90062098a159c21105661eac00b82b504721f1a15ac2130f790ace00b821304221ed411a87bc855b02443bf41f184a607c2155c00f000a002c1488297027909fe12482370e85086e3f38322802f005c3e140af8426084401a826280c7084c10888b8802f018c0f48325027e005c05782d305e60be417684d108ee133c15288fb01220eac20a82b4815f04fc1698325015e060c10d40af827e0b4c19280af043710b41a340af84220ea40e18045050604fc15588bf05f211d200bc063027e0ab400b821b015e0c9413f842d04220ea40e1804505060aae17684c484ff0b4c1a3421b827e0b9c19484c4815f133c13f84ca802f0ab4031813f05a607a419280d706aa084c007800504220aac41f82b3085a0c8417c8347015e132c158847700e223ec04883b108aa11b402c821b002e098401981050ef10d1e19b834286430bcc09f42b188de01ec256428b84ee1ec20c1c1e90752112c19081c280c70d6c2618063064a060c25f828b056210b419b834504fe0a4c25e42ad84ea09cc156428b80c6084c10887ad0f720a2c21683a908960fe40e1846d065a1f32145c35b09860c941a3828b0685060e1ad84c300c60c9406b82110556060c3d682b3085a0d0c1ae833310850ace1d4844b11e60acc41941838422060c3da435b80c60d42194c329115d018e0f480d7000a002c169835b097a0d7c2338063009206641d8845508da08443b982730eed0d7e260849d097e0a941ce82d306b612f41af82f7097e035423988bf07620c1a24ec2e907390fe610882170752112c4798833011a0dbc164439d85a60d6c25e835f064a130c1a1842d07520c8c0ac849a86bf0ce4260435b86b60d764578329066e130a1adc325042222bc19484c311860d0a156c49d08d9060e15682af030509fe10a821104fd0ac622583a9042220cc479836f011a0ac416384be86a70d4c3be82ad0f050d4e15882af0f65050e0f4839d08d900561ad801502860fe41a9835e854305641854085810a032c05d421b84e60d7410d82a0816b02bc44b80b4904707bc070478f8612048c08e878e8eaf02440e688fa816f0fb41f983a90896105c05b88328ea31d443ab88190482208a3abc24504ae20523a8c7570ea208f43a4491180ae0a0a46bc8d71055243e04682c68fdb042c3cf47eb8fda0e143f5490d83721002461c42d07521a540e148c185da0972458c1e101b5))) (q (ReplayFast.packedGroup 6 0x21f2029c83d1115013e0c38053009e04f21abc29306810176082805d012f025c1aac06d0019014602e818700a204f21a6c317071a0d0a1a3c12b028d0cf601e80c8832f042c0cb432985a60d4215dc12b0795070646a80070459031e01381ad018d041e0fd829b066e0aec42a810703821044215428b90021d7408c87f2828f07f40a340a185160282129c2530d7506c60b3884a82f7020401d40eb81d605ec2ae80950b5505ee04780930c0d05e60cf81ad0b2903ae2f5858b01221ada004c17b06e603aa002c009000903a600480e8829f00243e7409b8012026a0a6c009036104f6004817881f300240a740ed801203e2008c009027900360088009801a00240af816101da122c24481fb02b2121c0958495029a0f1c1f8838d01da00240af8161091612240fd815903a2121a077c72701de1fbc08a875881df048c08b873081db0ca407780ed04e50ca60408008814302843b2432181ee1cba184c04d0fa20c8a145c05701420a2a17ec31710ea083a109c317071a084a177c00301750a1e1968287113d05260fe8148806f0a6c01b42e7865a233a0f8c24b03e10b8e0fe883682df07940b7414183ae05020c8c1d703210b7e0f487348587237c0c342bb83f60bf417f828d0796103c0e088ca80c301841a142b583b6235a159c2db071d00760ed81f90d6a0aac1b783ed003a0632158c317020d0ab60fc888484f30c5c13c42ab92020812140c1db11fe23f213fc317120909e61f98417020d09d617082ac801b106400680ba84e71e3c184879b022a1e52004c00900dd097e0f0883084bb0c5c42a425380f6150a11bc3210e7e09fc173873a842f07ec43240af815e066202fc3390532017a10ac2f7065107be452807881cb0b741a1400583de0cac21e800501c9084619a8210842707744418206803b02341d488f2800b00fc00e800484230c4c1a14005800a20ba04dc005013505a600281688413001442341b1800a120a0bcc00510e1053e00282ba827f001421d413d800a0d62008c005002104de1fa812d833a1ad2083c29b041103ee07b813681d30014029842481bf1d2c37986f505b2169a068c29b10a900ce18b8032815b076c18c885281570bbc3cb40a785360d12016c23f04b21cea00cc22f0522200a002c019000a106401640a184ea09cc3b540578f5609e43e0403383ba214a00bc319002d0056123873c801707e41cc40058016006415a8015000a0e3410982b308fa120414b822f10290056002821300ae006415a803305be02841c6881901a20dec06780cb0029028618b838d05be028419b8297045e0cfc263842b04d62202050c337097a1304149830108560cfa00ac21304220e34404881d0ff6206c3a4878d04a605e400a4063862e0e344694061888e0812007c293068900160058161069a00141788018800b12dc25c800b066e001400780bb06360ad420f84b30726017e117828e806f0c640c74019801e02ea005c00b00dd005e1a0840b102100161ab8213000a084402f8017014e0a6c14b846704ba1f3c17c815d006d005e02f8057002e05b41aa800f000a058423d84af052e028425980bd011e068403180ad021a123408381bd0f0d005e00b801902c212ba00cc0ab002f018400b801881570a6c231406180be084402c8157014d006602f801900ae058423d401980c2017c05380bd0426085410882970536119c22d8331050209840ae801880c3017c0308471094e0a2423d40a785361192030c16101560a6c23081b1014d005e02f80050422002c06b80170142058403040ab85361162050c471052e0a6c25982b508c9005e050801702ba0a5c14d84b300c61192050c4990536058422f4017802e12340b0829b08b9005e0f2805f042608440d380a1052e12cc00b833d04ba0bb43ab84b68143035c0b080050422002c030c0610505017e02f829305360584234409f834e03dc0b3889a8107023c061405f852612d2019c0a105e20b0a016c0df092e020c25d81dd01d2017c267809f015611dc01683a307de0802016c0330426084401684c304c2053c12e402d85c600b4063409f81f6121402f84cf01be125c04184bb0352210409f809f098503ee04184bb01d2037c0ee803311e60ea41f6886f0401017e04184bb01d2037c0ee803300be210407d8485043a23ca07dc32f1085037e06f815f0561027e15884ad0066003c00282110016015c04f813d04321df206fc15301bd03a60fd84a481bf127c04184bb02be11bc25281fb0256037c24280e9117a067425840e98256020c25d81dd07da0ee4462812c81bf077419288a3008e0ea40b783ed1179015e10a82110662015c14040838106037c24281ef001e002c0ab80f110bd017e178805e81bf055c24f80df008e058423740df894a04ac1928083095a078401980df075a0ef409980f702ba125a041c16d02c20ac201ec1eb112100ce05584770106121404784ad01d2125c1a3800506b60de4261803d005a00ca074c0fb0976020c242815b07cd00ce0418485011a02ac1a38211058e00cc10987170e2a08e417684c2810702ac23b80e9065e133c04982b10426084410b826100c6020a10bc0e9025a0cbc26784c304320cc410882ab0f5503a60558477011a0d740468211042e0b0c1bd82c8806702ac23b8033012603a4267403380660ac2074c03307ce121400280ab04be) (q (ReplayFast.packedGroup 6 0xadc18a800705de08b403a805511aa03c41aa832f041202243a581d303aa024c19a834901cd024e34986650d661b2c37881fd0256024a03ac233056e001c1168011062a0cec0ac8075066a0b741ab842b085a106c1d482d1059e0a8c1878333045e0e3c11188c0871f197c19185fc80eb180c03a8664856f0584436425f86e20ada062c3a30189039e21583568143039c12f83150772028422040e5866a039202ac1f500aa0e6212fc337071d039e48180e7073a00f4073825f067a0e761ce831507730cd416e834386860d24215439d8cca0d6e19b800e84bf039c18a825f003a0cd416e8343085a0ea4225888b06b5097e0738161062a0e7419a82dd068610b41d4844b04be173a1cec603043619921ccc2ef01f20382073c15910d902ce02a81f501ce0bbc0594395911619321c7c3f3082e0e3a0d3c1ab034d0e0643986ae834f069435440c5804e069c06243798d5220442fb40c38342030a1adc4e310e613fa09bc137071d00fe14f803e8073222c1b6804d00710d2e191804d0271065e0d38196816702cc070434987aa091a190c88b0c290c16182804900961732182c8bb09c90bb619b838e849f0a6c12741b3833606ca001c00306f1091e1498246830307840c042e183760d22108c2d504210aae0ed82aa816f07a405b428b86320d02143c1fb03f21a120f6c31703d909fe14982970dc5099e19b8340842707ec109425f864621cc328421386da084a0e8c1fb03a109762ee812d0bb5014e0ee805281270dc40d0816701260f32127c2930a6907b60ee806081e703cc0f64247866e21ea089c4510226046c47641138f2a044c3cd41218f26091c09081130fc9091e3fe81170fb906060b3808f0301087e12d824f0e7908360cc86c684170ddc1c141c383f207ec28541a9852e14720c8c10b0321006e3db87bf0472091c3d5801b0e3106260c481c309dd06260d481a30a3105ae021822c828b04a40b5826281ff03fc0c48144836706cc1454015914207c400a8802825b075c09641ed827e074a0f5c33705260bf20e1c19d09e1030e04980c28327022c1544137886e075c09b403b807610644364079844a0b1a01dc0790076007403d86c302821b8208fc225008a0a1a03cc03b003a028403c405b83ea016a03cc38d03ba09e4103403f862e0d14210888a807700fc03c886d003a06e401d86a500f61b0c0f1815710a219dc309815d0256228c02383210c8500ee43681b9003a055c428803d02ba0044086806f11be00041418103044200ec08f861b006e172203cc03f10da007437a8693066e0a6c03c866503ce00dc095860305121acc36581fd02ce0f2c182843480f31a4c14d83370d9607f4416860300f2066c0dd81b70c661acc085819280f30c5c0a986330216052c1e183c90752105c1ca88f3068201e404682d3004a034a0d9c125080500fe436803f037200740ab803d10a2019c0ae81b30ec6070c3618643033e1b820e1c1b302ba04343b087690ece046c14f863c836706cc02580490bad06ce33780470c1d00fe37686f5003a1a4c13e8665008200fc3014041853e01240e1403f83ea01bc05c803f0082217a050c1fb0365015e05080568387082c0e141b5843e0bb413341b383f21a220c5c1fb025622dc45e4165885a10dc0e2884882a3059c43f40a9871a041a01fc0a9112600fc09e40398886221a00ec0391112007201cc01d0832054429c803909d6076c00e852f03f2054c27c81a304020fb41d484dd117e0e0201cc1510a7213ac0ed801d0a5e07e428280390a46067439b82010a8e0fb41d486cd04b900e60a88163036a0074008810f08320ddc07e830d06d20e0c094802105e600e20a8c01d02a2001427541518a2a0074297816503da054427c810d021608340d9837d088a148c3ce83710a950596282801d111e111401e85470a96115c291401d8a9e00741c6853902ca153c00e838d0a720cf427581e901aa0c5c008852f0a2a07f4095818b0a46059c16583a710e61b3426e854b03720bc4388418b8a2a043c2978011112e06cc1bb815d09ba13e40d3810b0fc20e143f1416582ae141200ec18b0a7205940f5801d09d507ae44481648317059400284eb02ae062a0b2c165066e153a0b2c1650a9e07ac44484ea83d705942a781eb0a72007613f8505064a106426e851503f6097c29180110a5e03fc0d2801d05020dfc1f0854a84ff14540fd812b116e216a12ec54b05d20d2a0f5c15702ca153c0c5c5050436223c2a3416583d614e40ee83170a2a07ec0b28547052621520b2c51503d614e40ee831702ca07ec482885510a60dbc14b82d30a820b042a58371031507ae19e8164801f0c5c007418b85c2148c14484dc82cb14540b2853903d6062c14985468317059429c81eb09d60a5c2a0818b07da216a0f5c1fb09d607a412e418b8752070c022835b050505960ab850509d6086c2a381e5062e14540b2853903f6216c13f885510a602dc1b7829705a6152c160854082cb05940fe852e82cb04ac275821b0a8e079418b84eb002214bc0b2834506860a5c16981cf0a81059606a842b085a0b2c1d4844b02ca059c47988330a4602341b781b303d6062a007c88b0842003a1c7c315001d0e06222854a86f303a443c4101820223aa1b9c2f1036e0de41c1435f88960e2a150c2a1023d0d76111801086b70884008435983ea) (ReplayFast.packedGroup 6 0xc540fd87d6816f018c056c01f03fe016619d805902be08cc03f8081037a053c07682fb070501660088375044a057c02c83bb06d1018e031801f015a026405b80a100d6155205bc0d700d6160c1c6821b02b215b2056c01f0132007c19d8233071a01fc0408159029e049409882fb0ea220e2031c01f071a0564031809980da026409e8011036e0402031c13b00c60cdc0fd80a102be02b42af85530396014a056c1dd040e0fb4031831710aa02b40c180b70b5d02b6008815f0466001c17780f102b60b4c056415b86ee082c0cd8185040a0b1c1f98223082e10cc1a2875102870a4c2d4413b83f60cec098c011021e0ddc050815f046601fc040814f0506049417d830b07061d44055819b0c6e170c140856881530c5c056885303b2138a032c40500c900ce05c833100a201bc02188f0803f02a4436801f0a1200ec33c829b0015007e07f838d036e007c008837300760ddc289840104220b54152850f085608bc484401f836e004401d837704160cd4169801f006607e432388a90bb902a6098813b0152077428c8153038213ba09dc86d026203fe0db801106ee237c07f413183f602a40ee813109fe0c5c1c6821303a2147c48283f306de105c01d83370422214c42a852105a60b040d44131871a21b40db81fb002200ec105833505a600ca052c0a500bd048e20b811c803f0a2400f8892823b0a6c133411b864a077c026811b1116112422982cb075e05ca071c32501c6050c09887f682370db4026813b1115045e0b0811702be056408e862700fe020408d815b021a0a0c1dd838505420df408a411d822e057c091811d022e056e0af8159010204341dd80aa824b0a0c1128010823b057c08b811d024718d40af807f00220a0c3158643044a08841fb83390c8218e41ef82a5050d047608b815f02b2048c1dd838500fe020408680ed022b045439487db023a1f4a091c1170237057c0ac8081021a0eec07741178102045a08cc8cd11f1045e0af816102b2046c086811902460434150823304c2045c264823a8233046430e86350c42079c09581fb0992089c38384348237236c0af810d02c2056403f837f037a0df41198265119a074c0ea81f7030e046c08b8237021209cc091c61d06da18fa08bc66b06da1bea08ac115022e048c39941158fe204543ad411b823618fc10f8638823703bc15b810902b619ac34c86bb0dfa1b5409583710e1209ba08cc2b90232046c092873082331fbc08c8758843f0a44142415b8492087c0ad42498492095412b874085731ffc39c811d0fc1090e3a6872104861d0a15bc755104e04743f442858e9e209412d882084db21dc1fb40ed81da0a0a113c62702ce18aa006c283050a089c136800c855b0b643ab41cd84d60732153c0f70c550a8e0ce8208850f0b5c20e82ce8147068c3c440998132028c006425187220b42116c26b039a1122104c85d03db0fac1e083d705c5073619c83e480af0adc02b41cb8ab2068c2a841c182920fac0fd81c080af21b40ac80568383068c100405780ae21b20d3c26b052a0ce41e54057834e22241a78351064e01b416980570b4215dc2c185b10b5e07ec19c8069854a2184167841d0791015e43182ef045601a402b41a7834e055c0d381c1007a16420e0c57b0b0e04ac0d385b303be0db40e0834b0ac107060b680c8835f01343978322834f169c2d9858703ba06bc2bd859d034e16dc19c81fb033a056426f81cb11ba08020d7c59d06da0c242b0827d09be02840a08590834f164403d815909bd056e406881f04a21d320aac5710216158a062c32b0381030e041806b016601d40aa80c302b6028418b82dd071a06ba061c0b300ea05540d3806b018603140dfc32f038106be19a824f01b5030e16e831b074a030a0d3c38d0d8d03161c686ea81070cf4035c2b700ea02cc041806b10d9020e1c685fe80d702cc1c6807501660adc18c815505ba020c0ad86c70d1e069c06282ef00d5065e0d2872b032d069e03a80b3056e0c640aa82dd0106056c00886c702b21a3c00380f1045a03140c282b904150316008830d018a18bc1e283db032d020e43983ab0746022404186c682b70e343574155871a1bb207ec29b002d039643b834681b707341a040898342022443940b390da018e00480630143015400382ef119a0822031c0b3062e028403180e5086e0fd421683a908560f040048075105217fc479808d018b00440ac868f061a19841a3862e80c701d405080b3062e039421b83f5085a112c1d480090d8e17dc031882b06de02340df819b035e063431480fd002102ce18b80a100ea1b6430786ed03ba06940fc82ad0d6a0a041b783ed0dfe0ea406d808d01660b4c17282c706ba1be2059c6d9034a077435a83f3082e0cdc1a640a1807a0022009c0c5085d00264368009016601d419e8013066a0b7405081a7050e07b2050c6af0d8e0c5c330868f02ce07f407281e3025610dc38283e880271b6435f81410dd9002618b807505460cd416e80e5085610b421b841b07520fd400480a110520de2004c10f02aa056c3e2806d05de02141c482cf02060dfc1bd80690f0a0a9c3cb81130f921db4009836100110a8e03a860f0d7e023c3c282ef01f1024e04983a681430e042ff407581420e3403a40838356020a0e6c3010855039e1d3841b0635024e20d83888113023c0e6407590da)))) (q (q (ReplayFast.packedGroup 6 0x784216836b086d03e60ac8002801b0cb400640c5842a0312078c1e5035d03a618f88f6810702f404140ad863a097a035c06b0159030e05e80c281c7002434040b3817a02ca03ac27100e901ae05e806a81a7044415040d1853e229c47a40a982ba138204ec1df01ee0272018c03104660eca04ec19f02fd01de00486cd0d21002e14b84228007000c005805d85e206e401f400b8016000c161800b019607dc43588e880b31a5403b403f8e220042007c2970a51002e036813d005e000c02780cb067603e402c80968007027400780030066017401d8335067a002c054803f01a2078c151403f807e144a005c5450536002a068c53701c60412054c0f10a59002e36b800b0dd50276001805d001e00cc06580d080070174007803301720d540748009013a208c00186f1015219ca001c00f01720d5400181d5013a03a4411802f001208cc02e80d301fe0b6c1d986d105461b9207fc0ff001e017400480b906aa0274074882300060754069810505460d4c32c410586a6198a07fc00f0066017400480b906aa000c0ea80d3005e01b436b82a30261034e00780b906aa000c0ea809d01d2208c0048033062e0174325869b0d0e1a441b6819d03f2080a02ec05d0076034c16a833501fe0022069c00f00ba00ec19e803305aa0cd400483130272034c09188c70a55034e27e83530a210176007803300120cf402e810501720d5400181d5013a00bc19b820f06e2113c22a83d107ea046c06982d305f207ac17e82970df1046e0cd81bb10ba1994365888d0c65041618986890d3a1a4c326819d03620e54135829306da07ac157827a80bb01f4004403380ba00ca01fc64b007e1a6a078c8e50cb1038e47280f081a3148432988e50d7902a636e86a100a61bfa007c00f01520cd401d40a9801e038c00480a901a2041433185d503720c643d381c5014f10b40534105801e038c00480d11152038c05486010bca057408785f90fda171a068c50309d2077c06a852d02ce0412054c00903ae038c007803b066a02a428185d50c960c640fd80d0815302a445485e504f20742054c33509d2144c0fd82170152151416982db0a7e073c00840e38012003c03e803a801f003c08e80e303fe01b409e802f01f2046a071c009023a078406a800f024a1b7433986a10de2059c0fe819d01c5049608e800f00da04f401780cb024a017c08d4125801203e40928335025a19b409b8658825b07ec19a831903a2085c1f587d7056a1b5c0a48297011a18ec17086f6824b192c343813b0d35047600780cb0baa04fc2f285f90012014c02f860c801f01b409e802f00120cec00786cd07520fb42168211025a03e41768124801f0c4c036813d005e0cdc07c811d0bae003c307413f82c2180209dc1f9033a1f2a096c12d0d12074432d407d80fa084209cc335024614d208dc1310676016400480d50cc61a44364812b03fa046a098c33b00b21baa092c0590dd9047619b811d02460cec02c85fe823b0474091c2d50685047600485e3118e17da029c19d00a5041629684390a25040607b890681ff0a6c17e40f98196017a078c66305aa1992050c2bd014103861c685a4819705b400440c983ca04e43fc40bb919a05a2056c319062a157a050c30b057e063204dc241102d022e19d829b084e13d203fc0b30b61010614d850c80130024020807f011602640b0867a811701fc0208009011619ec0ab804100fe022c28486450136176c02388df05361d9a04dc041001201fc04588990cf5022e01e80ff014101fe436816110da0104004867b00fe1602009c0130239016605c833d0372026c0b5833311e1010602c80410116002402f806d027a00bc11981610d661abc1d98335048e1ab420482db045e094202fc05d02c202da02cc04102c20024045805f00b2010202fc58900ea1aba020c08b0082002428d8157015901060458009015a21b40ab829b010e17a401d83350d4e054c02086230d5e042c0a583c9082e1034145828d00be0b5413486ad05ce1ac2043c05b03ea02e446f813f01c2021c0e940ad90da022c00480bb0a36032405640bb90da022c00480cb017602b6202810f0372057405681030225032e436889910da022c0048651006609f435740bb8ca200dc2f440ad89de16f401b86148117022c04c808b01fe022c44b808b014306dc008820b01960c340b1408b801221b40ac803d014215cc00885a506ee164c17780bb01f2022c0af8567068e0f141e48391081a0c6c12385a30b420cb411282c8814300f403fc0a100d60cec008810f05de08cc0af80f900fe02041418125029e0d9c06f82fb0e46170413a863080c707f40958337053621841e583c905fe048a02ac0270035007e16a82db0dc9006e14d81ef023900260318009015a19fc00f8055052601b409e802f04660ecc00d867c815b0154031801f03fe040202ac00900c615f405680c28043041407c802112210026031801f0012043c1c680f102620a4c19b831500da04f401781ff02be08cc1d98247080e103c1c9844b07ea10c419f813b00aa219c19081b310b904ee2f782db0bd504c60ff81010bda1aa40af80550c4a219c0d182088203017405b40f183fe035c05bc159012f07dc08c405586b2016c04b400980c6007c05b838d001216342c78335052609ac02a80f10aad01560fd8055057615ba078c293066a) (q (ReplayFast.packedGroup 6 0x1ae000860480cb0004305406380021842030c0010be1017e00084ec80bb0004320405b8002172a02cc0010c7d015600084fa80a7000431c40518002179a020c0010df500e60008542806f000434c4035800219aa019c1db043a23f2018c0310b72012c2e24031808e012430b402f8002045a007c00f0075008608a80ef070a02aa009c2f506a1003e10a8001001e004c0718517003f000403d401391c2003c00085250066004c360827d0ca9003e10a8001001e05b428b80130c9e007c351818700a2019200fc00106e20c74019869f11de0e2c0e4822c801f000400f800f02da00cc05c88df02d6061c1548013061e0c44010870104fa19d2010c00103f60a941b88021025623bc430826d0db5008600081fb0cba19c41fb8339034e09ac1ef81c907c5007e00781fb000205b401985490a62237c0b3819d030e004c2a681950a0e0dc41af83d8801f000444c816d0a76000444c80330dde09f4009866680130004153865c800300040044003817a21b2000c001000601ac43640038042000400180f9002208cc0f18153001e007c0178165056100be000803b00fa0c5c19a816d0386062407f87f700c2081415588ad068a0acc13b82d307da0dbc1c183a9019a22c41d9808d0a7a01e429f401f800200ec03e816d003e00bc1788711033609e442e825c805f000408385e4803f1394273819109c1003e00880010006043c0a98021003e078c07c803b066a0c5c018807d005e034401a82f10e220dd40cd80cd014e0ea422588b1070e02340ba82c7001e0894055862e806b000431886c90dd601dc158402f8002007c07c800300760044087815300fa08cc017850d0a4e13cc17883750216037c3fa82db0fd500c62ef85f301b61702010c0010062008401c403190da05b40008087000500be000807d0a6d007e0b0886d0002055c00140018002002200dc19d00e9005e085819f0edd004e0fa805b017203ca005c3ab0746031a000c00b02ae0002007c1e102da03d4011890f00610006007802f001600ec19e816d002e00040ae801f05ba006c2dd80130bb9006e16e801b0b72018c2df401b85ba006a00fc5530ab2155401f8550800300bc01d810f067a06e402e806f062e057400081030226171c14d82d500a5005e007802f001600ec19a801702ba007c16e80fc803f00d42b6857f0aca007c4554035806e15c42b1815501b9005e087800b02da00bc0dc805d00de05740008103016e044c01b8618801f002c0ab802f001600ec19e8041017a020c01a800f00aa138a007c01105ba02f419a800b046600bc00b8089001e053c110815d073d0106005833d005e010427184e500ab139c01f80a8808300bc005803b01aa078402084d909ae1354061815d09a50106087800b02da00bc0dc805d00de05740008103016e044c27b403f81ca02ca01ac50b09ae0224272401f808e0eb41d583bd07a202741c280fa80270c5c009401b862e0152005c00b005e21b2005c02f008206ec01d8233021e00d41c6800b05a600fc00f400b871a0104119810f006a00bc01d801b00161a3200dc38d008208cc087803502a600bc01d833502da006c29385330a0208bc14b816703fa0c5c0f1812b068210ac20d82cb06060b3200dc1bb0466043c01a8153005e00ec19a829b062e0d04218839b00360bc406781290212016403f401b80220e0c1b28129004a006a01ac01103760be401a80e1007e0512020c0cb005e00ec19a805f071a004407080410116170427988050c5a029414540418022038418b81e3005e00ec020806d0d8a0b6c015801a81c30be40e74041802208cc19a807700820b4c16d82d501b60382020c02f0682036c02040dd82e202ca03bc42b085a0f5c1d480b30bbe01dc06e88b1029a047a065c05f03c600bc01d83350466032c16982db05aa0e3407080df01ce036c2e080af0c5d039e2f980af0d8d037e008853301be14da070c0110d1a1a4406fc03f0446033413140db8166042c0b840cb862e078c017838d049e0d04215842d07ae0ea439280cb01661704317819909e5032e2f9820d00d902ce0cf815080eb075c1fe405f805e017a036c02f071a149a02fc16d11b210a40e981f502c500be0b0802e80631aac458402f805e00c4070838d00ea032c3768159004202ca017c0310196056402f823300da04f401783b301be0e3419b827f01b5037e1c686ca81b71a4c3768665025607f4485408986320222061c0f7025607f40b3819f026a0e140bb408985ba022205bc0e70d9900c60b08030816707dc0ac811880a70cd406d40318062014a027c16d012d00c601080310196058400481bf02b2043c177838d0676037c0af81bd0206013c14980c30b41013e18081210826159c056863080630e340b0804f006209fc03fc33500fe107c1c98247051e08bc371407f803e0cd4168831b045e1b92035c16100720084029c0cb016d00e60b08009007203e40df8052807303e4059815902be002407881d7010201ac0598337007208cc0fd885510a601fc16982db04ca050a078c5a10ae616042ad8567025603dc07840398166160c2aa80390ad9014e07c80b300a616142d285b5118e166a029c0f902b202cc08280530b5e1684463859680a703e4059833706760a4c08880df05aa15e4029859882230bf442c8578820b02cc2c1835b0ad901fe149807e81ff) (ReplayFast.packedGroup 6 0x20ec387401380e6005c02d801300f5005e01380fd0156004e48388e31145003e0b08033001e00d405b400f9132055c0b0803f00c2032c192818f000a058446f80ed121a0102002c15d02ae00140b08067001e0124009807d007a005c014808b06da1dd2014c01302c200cc0ae8157000a0584033800f0092004c03e801711ce0dbc486886c802f01ec02680cb00ae06e408680170149004e0ab800f000a058403380130056218c014841900ad00ae024870d10c6022a009c16102ba0d44067883a800b001403e800f02ae035c13e804e801f003c01a8056801f0cf40158157001e027400f80c703be057402c80f70256012c48383b70782051c070400f82ae05740b0800f005e00c40ae85c502ae0584033801305d602e4118863b080a00ec44b80b5006e189404a875e805f0584009815d000608c4202803b02f600dc38b402b80fa00ac00285e28057035c015815700720584033815d0ece015c017802710761c2a017c2950c3d00ae20c807c800f00bc04c800702be00bc0ac8081046600ac016801500ba0dfc050400782be001c0158078800f01dc0af816102b201b4017802b0106021c032800700b501de0b0815f00ee00ae040810f046600b400a837f01a5000e015800281170a7400140858496000a034c23f0005015611c800280a708d4001403980e200e2022c071001d00a6014800280830a640014039822201243244037845e000a01ac0bd120500b6132802d000500561308015000500ce00f801d803a003c436400b814a01ec05980ca8007000c01986e70066000c068803700aa07a401a8419064e167c3728339001500d60198003069e0342005c09311f5000e0b08041000600dc02a800b117e14fc45181570cd1002e01b8055000600e42d584db058a055c2ba4003800600e4005803d0b15002e01a80030756105401c803700aa002c01e81e9088a021405886b700d20ab43c280e9070a02fa005c003007a1ae2001c003006a0eac1e8800b088a0112005c00b02ce00e401b805506e221340c0817902ba15a2022c035111e1bda001c03700aa0c940058167007209c402b81a1109a00e41388057006e0154020815702ba000c04f86368083111401a4039883200d601b805502c200e401a88a3075a0ef4023810303ca0574029810100f900d60ab8034806f023c020833107f602344278045011620b401a83d30206057401b80530016067c0b38106811f00cc068808b911e0106444803301a201f401980d10082022c01c815704fa00d2045c03302c20342019c08b088a022c41c800b0832222402a81dd0066223c02b4033834a00cc10081ed0d2d022e005808b0282040a045c02f013200dc0ee800b03f202a40af819700a50216046885701d501a616c8091018223ea032c1a50559015603280690aba01542f581e30c121114005860701d6059c0d080ad06e20e5a02ac055007a17f2034c41900c9015600580650bc210642ae81f903ba07fc1a88197002202142e18153061a025a005c0df00aa1b1420c835105d2223c2ca86d30da2222436782a50bea002c06a83b106720c1a02ac16100aa1b1406f8069000a17d2034c52901be0c9434180690cae011c09580c906da223c367406980aa055c36240558a52015436780df03ba0314369808b0be9015644780de807f007c00ec01d02ae007407c80f101f6054c0518054803b21b407c80fb03fa007419c8011014e00fc0db8373041603741698068807f03ec07c80a70186046401f810903ed022e19c80ae80ff03940858050800f07cc436815905de001c05d406d83ba079c0454063826620d41db404b80e20124025809c80bf1e2c0e9404f867a0062026c003019500b6016806d009e023c3a2404b809603bc026805e8097012c023806280930124025801880eb01dc03c805b00fe0174366884500e9023e036823f0ea501b6016804f04aa08f43a3404f84b2095c04d402d84861c8412d824510250056027801503e200b2027c015009e093411a8746809f1d041208806801717d447e86d0800705b4005802f0005002e194801901c6002c03682e9009e023c0b08002811f03543328663111e0c940568661039a104a027c08f03560dfc3bd400b81c605b405e801901620ba4027815d00f6002c0b080a68017023c00588f281c70064047816d017a1dfc058844500db05b404b816d0032023c0ae807b035a00bc0538027074223ca00cc0e300da111400c40e3883201b200cc5d500da223c2e988630ba208642eb823305de08ac00c40d9867a016a03ec161067a03e40ab80f500a2011c0f2815d00fa007c07180f701ce067c06c80f3037222ca06cc08f01b20412088c305008e178a084c15d00a9041e0ef812b01ee05f409940bf817e1e02082c167011e2252000c001044d015e00080568207000412940ff8002132207ec0010af503ee000853081f3000428b40f58002193a079c0010b0d03c6000853a81df00042a440e780021a2a072c0010bf5038600086da81bf000436a40dd8002153206dc0010dbd034600086e88197000432a40c780021b02061c0010a4902de0008590815700042b040a9800216b2053c0010a0d0296000865c813b0004338408b8002199a044c0010ce9021e000856a81070004321407f8002189a03ec0010c4101ee000861c80f300043154077800218d2036c0010bb1))) (q (ReplayFast.packedGroup 4 0x740198045001201bc46c88df0326010c001830f0666000414180d7021e01c4019815301fe01d4011801104420d8c114817b00410016002800d0f5e014c3dd400d810a01a43d44009800e0394000801d003e0184004801900d6014400d83eb02a60f5c059805a80130394004800b800e0072004c01f00c20004035819d03160142002c7b70f5601543df400383ee017a000c00302c2000400e815d111e0d3c1938231080a05ec115801480070584000886300390006002888f000a055c0ae807d001e05b40008009001a071c095804f014a002c0cf810b07b20f741e783b505be049c0448025036a000a006c00902ba0cf4086800d01aa01fc381400d8012003c0f1807d02ae003413780a4801b0cf4004800f00fa003407281fd02ce04bc1e18346801b00140b088d10002003c0f1807d008e04cc1db83bf106a0ebc22680db065a10fc46f800c8013000400781e300fa055c0ae807b0256036403c80d5008e018a000c07d02ba055c009807b0256003c0b680d90012000406a8325008e07f4097816f07860f6417140138026003c03e815702ba06e408684ab0011004e19e800f03c601f40ab815d0026016c03d80d50256228c1d3883500f1004e009800f02da03dc0ab804d01f9004e00781e302da01f4002815702ba05841dd87930026) (q (ReplayFast.packedGroup 1 0xc115888f0001002e1a8800080130bdc000400785d20002001c2f30003002c0388001002208cc436837505e20e0c066802c8003001c4368001000e) (ReplayFast.packedGroup 0 0xb000608c400080030009000600482ef000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14085 : (runProg 6 (evenMask 217) (s14085,get4 s14085 0) p14085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h15 h16 h39 h62 h63 h79 h80 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u87 := (R u119 (R u88 (R u71 Z1184 71) 88) 119)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u120 (R u119 Z2815 119) 120) 127)
  have u118 := (R u120 (R u119 (R u88 Z2870 88) 119) 120)
  have u116 := (R u120 (R u119 (R u88 Z2873 88) 119) 120)
  have u104 := (R u120 (R u119 (R u88 Z2876 88) 119) 120)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3032 123) 124) 127)
  have good : Claims4 f s14085 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7722 u116 116) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1627 u16 16) u24 24),Z3677,Z5141⟩,⟨(R u88 (R u71 Z385 71) 88),(R Z1972 u104 104),(R Z4168 u107 107),(R Z5516 u87 87)⟩,⟨Z929,(R u45 Z2306 45),Z4802,Z5797⟩,⟨Z1330,(R u124 Z3094 124),(R Z4968 u87 87),(R (R (R Z7197 u16 16) u80 80) u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7798 u104 104) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1750,Z3722,(R Z5335 u87 87)⟩,⟨Z498,(R Z2056 u56 56),(R Z4372 u87 87),(R (R Z5566 u87 87) u107 107)⟩,⟨Z1004,(R u62 (R u45 Z2337 45) 62),Z4831,Z6795⟩,⟨Z1416,Z3433,Z5003,(R (R Z7434 u16 16) u80 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1825,Z3848,Z5398⟩,⟨(R (R Z587 u11 11) u16 16),Z2183,(R Z4568 u107 107),Z5620⟩,⟨(R u88 Z1124 88),(R Z2457 u16 16),(R Z4862 u107 107),(R Z6842 u116 116)⟩,⟨(R u29 Z1470 29),Z3536,Z5077,(R (R (R (R Z7463 u16 16) u80 80) u104 104) u118 118)⟩⟩,⟨⟨Z294,(R (R Z1867 u104 104) u116 116),Z4000,Z5455⟩,⟨(R (R Z718 u77 77) u80 80),Z2255,Z4752,(R (R Z5693 u91 91) u107 107)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R u49 Z2531 49),Z4916,(R (R Z6933 u16 16) u80 80)⟩,⟨(R u29 Z1506 29),Z3589,(R Z5105 u87 87),(R Z7583 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7740 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1631 u16 16) u24 24),Z3683,(R Z5151 u107 107)⟩,⟨(R u75 (R u65 Z446 65) 75),(R (R Z1976 u104 104) u118 118),(R Z4258 u87 87),(R (R (R Z5526 u87 87) u91 91) u107 107)⟩,⟨Z934,(R u109 Z2314 109),(R Z4813 u87 87),(R Z6677 u118 118)⟩,⟨Z1355,(R u62 (R Z3182 u61 61) 62),Z4980,Z7216⟩⟩,⟨⟨Z159,Z1757,Z3741,(R Z5354 u91 91)⟩,⟨Z502,(R (R Z2133 u107 107) u121 121),(R Z4448 u107 107),(R Z5589 u91 91)⟩,⟨(R Z1039 u116 116),(R u109 Z2357 109),(R Z4839 u91 91),Z6803⟩,⟨Z1424,Z3452,Z5012,(R (R Z7444 u16 16) u80 80)⟩⟩,⟨⟨Z262,Z1829,Z3873,(R Z5422 u87 87)⟩,⟨(R u75 Z594 75),Z2187,Z4602,(R Z5656 u91 91)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z2461 u16 16),Z4871,(R Z6855 u128 128)⟩,⟨(R u29 Z1480 29),Z3542,(R Z5082 u107 107),(R (R (R Z7487 u16 16) u80 80) u128 128)⟩⟩,⟨⟨Z298,Z1871,Z4016,Z5466⟩,⟨(R Z722 u77 77),(R u124 Z2280 124),Z4761,Z5712⟩,⟨(R u93 Z1286 93),(R (R Z2574 u116 116) u118 118),Z4942,(R (R (R Z6940 u16 16) u80 80) u116 116)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3596,Z5116,(R Z7613 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7769 u104 104),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u113 (R u65 Z1695 65) 113),Z3691,Z5160⟩,⟨Z472,(R u39 Z2031 39),Z4288,(R Z5535 u87 87)⟩,⟨Z989,Z2329,(R Z4817 u87 87),(R (R Z6780 u16 16) u80 80)⟩,⟨(R Z1381 u11 11),Z3333,Z4986,(R (R Z7400 u16 16) u80 80)⟩⟩,⟨⟨Z185,(R (R (R Z1814 u67 67) u103 103) u115 115),Z3761,Z5366⟩,⟨Z508,Z2152,(R Z4496 u91 91),Z5601⟩,⟨Z1105,(R u109 Z2364 109),(R Z4844 u91 91),(R Z6813 u118 118)⟩,⟨Z1451,Z3458,(R Z5023 u107 107),(R (R (R Z7448 u16 16) u80 80) u118 118)⟩⟩,⟨⟨Z282,Z1833,Z3877,Z5432⟩,⟨(R u75 Z601 75),(R (R Z2214 u11 11) u59 59),(R Z4676 u107 107),(R Z5665 u91 91)⟩,⟨(R u88 Z1238 88),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4905,(R (R Z6862 u104 104) u128 128)⟩,⟨(R u93 Z1493 93),Z3566,Z5092,(R Z7496 u118 118)⟩⟩,⟨⟨Z353,Z1924,Z4080,Z5476⟩,⟨(R u113 (R u65 Z875 65) 113),(R u124 Z2284 124),(R Z4787 u91 91),(R Z5732 u107 107)⟩,⟨Z1310,(R u62 Z2965 62),(R Z4954 u91 91),(R Z6987 u118 118)⟩,⟨(R u93 Z1531 93),Z3617,Z5122,(R Z7620 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7781 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1723,Z3715,Z5320⟩,⟨Z488,(R u39 Z2037 39),Z4328,(R Z5546 u87 87)⟩,⟨Z997,(R u45 Z2333 45),(R Z4826 u91 91),(R (R (R Z6785 u16 16) u80 80) u104 104)⟩,⟨(R (R Z1385 u11 11) u59 59),Z3393,(R Z4995 u91 91),(R (R Z7412 u16 16) u80 80)⟩⟩,⟨⟨(R Z189 u67 67),Z1821,Z3794,Z5377⟩,⟨(R u79 (R u75 Z539 75) 79),Z2166,(R Z4532 u107 107),(R Z5611 u107 107)⟩,⟨(R Z1119 u24 24),(R u45 (R u39 Z2393 39) 45),(R Z4853 u107 107),(R Z6834 u118 118)⟩,⟨(R u124 Z1458 124),Z3528,Z5073,(R (R Z7454 u16 16) u80 80)⟩⟩,⟨⟨Z289,Z1837,Z3976,(R Z5447 u91 91)⟩,⟨(R Z692 u16 16),Z2246,(R Z4739 u91 91),(R (R Z5674 u91 91) u107 107)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),(R Z4909 u91 91),(R (R Z6869 u116 116) u118 118)⟩,⟨(R u29 Z1502 29),Z3574,Z5097,(R (R Z7552 u116 116) u118 118)⟩⟩,⟨⟨(R (R (R Z378 u7 7) u16 16) u24 24),Z1943,Z4128,(R (R Z5509 u87 87) u91 91)⟩,⟨Z907,(R u124 Z2288 124),(R Z4793 u107 107),(R Z5755 u107 107)⟩,⟨Z1323,(R u124 Z2988 124),Z4959,(R (R Z7188 u16 16) u80 80)⟩,⟨(R u29 Z1554 29),Z3633,(R Z5131 u91 91),(R Z7699 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7733 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1628 u24 24),Z3679,(R Z5142 u107 107)⟩,⟨(R u88 Z391 88),(R (R Z1973 u104 104) u118 118),Z4170,(R (R Z5522 u87 87) u91 91)⟩,⟨Z930,(R u45 Z2308 45),Z4806,(R (R Z6297 u16 16) u80 80)⟩,⟨Z1335,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z4970 u87 87),(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7802 u104 104) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1752,Z3724,Z5341⟩,⟨Z499,Z2083,(R (R Z4376 u87 87) u91 91),(R Z5567 u87 87)⟩,⟨Z1005,(R u45 Z2338 45),(R Z4832 u107 107),Z6799⟩,⟨Z1418,Z3434,Z5005,(R (R Z7435 u16 16) u80 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1826,Z3854,(R Z5403 u107 107)⟩,⟨(R (R Z588 u11 11) u16 16),Z2184,Z4572,(R Z5638 u107 107)⟩,⟨(R u88 Z1135 88),(R Z2458 u16 16),Z4863,(R Z6848 u104 104)⟩,⟨(R u29 Z1473 29),Z3538,Z5078,(R (R (R (R Z7467 u16 16) u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z295,(R Z1868 u116 116),(R Z4004 u91 91),Z5457⟩,⟨(R (R Z719 u77 77) u80 80),Z2257,Z4753,Z5708⟩,⟨(R u88 (R Z1248 u87 87) 88),(R u113 Z2556 113),Z4937,(R (R Z6935 u16 16) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3591,(R Z5106 u87 87),Z7585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7741 u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1632 u16 16) u24 24),Z3684,Z5152⟩,⟨(R u75 (R u65 Z447 65) 75),(R u39 Z1982 39),Z4270,(R (R Z5527 u87 87) u91 91)⟩,⟨Z941,(R u109 Z2315 109),(R (R Z4814 u87 87) u91 91),(R (R Z6716 u16 16) u80 80)⟩,⟨Z1356,(R u62 (R Z3183 u61 61) 62),Z4981,(R Z7242 u116 116)⟩⟩,⟨⟨Z160,Z1760,Z3758,(R Z5358 u91 91)⟩,⟨Z504,Z2136,Z4450,(R Z5593 u91 91)⟩,⟨(R u29 Z1044 29),(R u109 Z2359 109),(R Z4840 u91 91),Z6807⟩,⟨Z1425,Z3454,Z5014,(R (R (R Z7445 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z263,Z1830,Z3874,(R Z5424 u87 87)⟩,⟨(R u75 Z595 75),Z2188,Z4604,(R (R Z5657 u91 91) u107 107)⟩,⟨(R (R (R Z1171 u7 7) u24 24) u55 55),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4883 u107 107),(R Z6856 u104 104)⟩,⟨(R (R u29 Z1483 29) u61 61),Z3543,Z5083,Z7490⟩⟩,⟨⟨Z299,(R u45 (R u39 Z1873 39) 45),Z4024,Z5468⟩,⟨(R u49 (R u1 Z840 1) 49),Z2281,(R Z4762 u107 107),Z5718⟩,⟨(R (R Z1304 u91 91) u121 121),(R (R Z2649 u56 56) u60 60),Z4947,(R (R (R Z6941 u16 16) u80 80) u118 118)⟩,⟨(R u93 Z1527 93),Z3614,Z5117,Z7615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7770 u104 104) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3707,(R Z5178 u107 107)⟩,⟨Z475,(R u39 Z2032 39),(R Z4292 u107 107),(R (R Z5536 u87 87) u107 107)⟩,⟨Z991,(R u45 Z2330 45),(R Z4819 u87 87),(R (R Z6782 u16 16) u80 80)⟩,⟨(R Z1382 u59 59),Z3335,(R Z4991 u91 91),(R (R (R Z7403 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z186,(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115),Z3762,(R Z5367 u107 107)⟩,⟨Z509,Z2156,Z4516,(R Z5602 u107 107)⟩,⟨(R Z1116 u24 24),(R Z2381 u126 126),Z4849,Z6815⟩,⟨(R u124 Z1452 124),Z3493,Z5024,(R (R Z7450 u16 16) u80 80)⟩⟩,⟨⟨Z284,Z1834,Z3878,Z5436⟩,⟨(R Z617 u80 80),Z2242,Z4735,(R (R Z5666 u91 91) u107 107)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R u49 Z2496 49),Z4906,(R Z6863 u116 116)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3569,Z5093,Z7498⟩⟩,⟨⟨Z366,Z1936,Z4084,(R Z5488 u107 107)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u124 Z2285 124),Z4788,Z5733⟩,⟨Z1315,(R Z2970 u60 60),Z4955,(R Z7000 u128 128)⟩,⟨(R u93 Z1532 93),Z3618,(R Z5127 u91 91),(R (R Z7622 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7786 u116 116) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1735,Z3716,(R Z5321 u107 107)⟩,⟨Z489,(R u39 Z2039 39),Z4332,(R Z5552 u87 87)⟩,⟨Z998,(R u45 Z2334 45),Z4827,(R (R (R Z6787 u16 16) u80 80) u116 116)⟩,⟨Z1413,Z3395,(R (R Z4996 u91 91) u107 107),(R (R (R Z7417 u16 16) u80 80) u116 116)⟩⟩,⟨⟨(R Z190 u67 67),Z1822,Z3823,Z5383⟩,⟨(R (R (R u75 (R Z562 u67 67) 75) u91 91) u107 107),Z2175,Z4536,Z5612⟩,⟨Z1120,Z2435,Z4854,Z6839⟩,⟨(R u124 Z1459 124),Z3530,(R Z5074 u87 87),(R (R (R Z7455 u16 16) u80 80) u116 116)⟩⟩,⟨⟨Z290,Z1838,Z3980,(R (R Z5448 u91 91) u107 107)⟩,⟨(R Z694 u16 16),Z2247,Z4741,(R Z5675 u91 91)⟩,⟨(R u88 Z1244 88),(R u49 Z2525 49),Z4910,(R Z6871 u116 116)⟩,⟨(R u29 Z1503 29),Z3575,(R Z5102 u87 87),(R Z7554 u116 116)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z1945,Z4148,(R Z5510 u87 87)⟩,⟨Z920,(R Z2290 u107 107),Z4794,Z5756⟩,⟨Z1327,(R u124 (R u123 Z3081 123) 124),Z4961,(R (R Z7191 u16 16) u80 80)⟩,⟨(R u29 Z1555 29),Z3635,(R Z5133 u91 91),(R Z7704 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7734,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1629 u16 16),Z3680,Z5143⟩,⟨(R u75 (R u65 Z434 65) 75),(R (R Z1974 u104 104) u118 118),Z4172,(R (R Z5523 u87 87) u91 91)⟩,⟨Z932,(R u45 Z2310 45),(R Z4807 u107 107),(R (R (R Z6345 u16 16) u80 80) u128 128)⟩,⟨Z1336,(R u62 Z3169 62),(R (R Z4973 u87 87) u107 107),(R (R (R Z7201 u16 16) u80 80) u128 128)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7803 u104 104) u116 116) u118 118),Z141,Z141⟩,Z1755,Z3733,Z5343⟩,⟨Z500,(R u45 Z2084 45),(R Z4404 u87 87),(R (R Z5572 u87 87) u107 107)⟩,⟨Z1009,(R u62 (R u45 Z2339 45) 62),Z4833,(R Z6800 u116 116)⟩,⟨Z1419,Z3439,(R Z5006 u107 107),(R (R (R Z7438 u16 16) u80 80) u116 116)⟩⟩,⟨⟨Z247,Z1827,Z3861,(R Z5418 u87 87)⟩,⟨(R (R Z590 u11 11) u16 16),Z2185,Z4596,(R Z5653 u91 91)⟩,⟨(R Z1146 u118 118),(R Z2459 u16 16),Z4869,Z6849⟩,⟨(R u29 Z1474 29),Z3539,Z5079,(R (R (R Z7473 u16 16) u80 80) u128 128)⟩⟩,⟨⟨Z296,(R (R Z1869 u104 104) u116 116),Z4008,(R Z5458 u107 107)⟩,⟨(R (R Z720 u77 77) u80 80),Z2260,(R Z4754 u87 87),Z5710⟩,⟨Z1254,(R u113 Z2557 113),(R Z4938 u87 87),(R (R Z6936 u16 16) u80 80)⟩,⟨(R u29 Z1508 29),Z3593,(R Z5108 u87 87),(R (R Z7606 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7742 u104 104) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3686,Z5158⟩,⟨Z459,(R (R u39 (R Z2001 u7 7) 39) u55 55),Z4272,(R Z5532 u87 87)⟩,⟨(R (R (R Z986 u67 67) u91 91) u115 115),(R u109 Z2322 109),(R Z4815 u87 87),(R Z6723 u104 104)⟩,⟨Z1357,(R u62 Z3280 62),Z4982,(R Z7264 u128 128)⟩⟩,⟨⟨Z161,Z1763,Z3759,Z5363⟩,⟨Z506,Z2150,Z4452,Z5598⟩,⟨(R u93 Z1076 93),(R u109 Z2360 109),(R Z4842 u91 91),Z6811⟩,⟨Z1427,Z3455,Z5016,(R (R Z7446 u16 16) u80 80)⟩⟩,⟨⟨Z267,Z1831,Z3875,(R (R Z5425 u87 87) u107 107)⟩,⟨(R u75 Z599 75),(R Z2210 u59 59),(R Z4652 u107 107),(R Z5658 u91 91)⟩,⟨(R (R (R Z1172 u7 7) u24 24) u55 55),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4884,(R (R Z6857 u104 104) u116 116)⟩,⟨(R u93 Z1485 93),Z3563,(R Z5088 u87 87),Z7494⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u109 Z1906 109),(R Z4028 u107 107),Z5474⟩,⟨(R u113 (R u65 Z866 65) 113),(R u124 Z2282 124),Z4763,(R Z5719 u107 107)⟩,⟨Z1307,(R u62 Z2754 62),(R Z4952 u87 87),(R (R (R Z6945 u16 16) u80 80) u128 128)⟩,⟨(R u93 Z1528 93),Z3615,Z5118,(R Z7617 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7775 u104 104) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3710,Z5314⟩,⟨Z478,(R u39 Z2034 39),Z4294,(R Z5537 u87 87)⟩,⟨Z992,(R u45 Z2331 45),(R (R Z4820 u87 87) u107 107),(R (R Z6783 u16 16) u80 80)⟩,⟨(R (R Z1383 u11 11) u59 59),Z3337,(R Z4992 u91 91),(R (R (R Z7405 u16 16) u80 80) u116 116)⟩⟩,⟨⟨Z187,Z1819,Z3763,Z5368⟩,⟨Z510,Z2158,Z4520,Z5603⟩,⟨(R Z1117 u24 24),(R u45 Z2383 45),Z4850,(R Z6817 u128 128)⟩,⟨(R u124 Z1454 124),Z3512,(R Z5036 u107 107),(R (R (R Z7452 u16 16) u80 80) u128 128)⟩⟩,⟨⟨Z287,Z1835,Z3879,Z5438⟩,⟨(R u45 (R u29 Z628 29) 45),Z2243,Z4736,(R Z5667 u91 91)⟩,⟨(R u88 Z1241 88),(R u113 Z2509 113),(R Z4907 u87 87),(R Z6864 u118 118)⟩,⟨Z1500,Z3570,Z5095,(R Z7516 u116 116)⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z1937,Z4088,Z5489⟩,⟨Z883,Z2286,Z4789,(R Z5738 u107 107)⟩,⟨Z1317,(R u124 Z2986 124),Z4956,(R (R Z7011 u104 104) u118 118)⟩,⟨(R u93 Z1534 93),Z3619,(R Z5128 u91 91),(R (R Z7626 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7795 u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1736,Z3719,Z5322⟩,⟨Z496,Z2043,Z4350,(R (R Z5553 u87 87) u107 107)⟩,⟨Z999,(R u62 (R u45 Z2335 45) 62),Z4828,(R (R (R Z6792 u16 16) u80 80) u128 128)⟩,⟨Z1414,Z3397,(R Z4997 u91 91),(R (R Z7420 u16 16) u80 80)⟩⟩,⟨⟨(R Z191 u67 67),Z1823,Z3830,(R Z5384 u107 107)⟩,⟨Z565,Z2176,Z4556,Z5618⟩,⟨(R Z1121 u24 24),Z2452,Z4859,(R Z6840 u104 104)⟩,⟨(R Z1460 u91 91),Z3531,Z5075,(R (R (R Z7460 u16 16) u80 80) u128 128)⟩⟩,⟨⟨Z291,(R (R Z1865 u104 104) u116 116),Z3988,(R Z5449 u91 91)⟩,⟨(R Z695 u16 16),Z2249,(R Z4745 u107 107),(R (R Z5687 u91 91) u107 107)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R u49 Z2528 49),Z4911,(R (R Z6873 u116 116) u128 128)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3577,(R (R Z5103 u87 87) u91 91),(R Z7580 u104 104)⟩⟩,⟨⟨(R u71 Z380 71),Z1948,Z4152,(R Z5511 u87 87)⟩,⟨Z924,(R u45 Z2297 45),(R Z4799 u87 87),Z5769⟩,⟨Z1328,(R u124 (R u123 Z3082 123) 124),(R Z4966 u87 87),(R (R Z7192 u16 16) u80 80)⟩,⟨(R u29 Z1564 29),Z3639,Z5138,(R (R Z7706 u104 104) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7735 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1630 u16 16) u24 24),Z3682,Z5150⟩,⟨(R u65 Z440 65),(R Z1975 u118 118),Z4254,(R (R Z5525 u87 87) u91 91)⟩,⟨Z933,(R (R u45 Z2312 45) u61 61),Z4808,(R Z6513 u118 118)⟩,⟨Z1345,(R u62 (R Z3181 u61 61) 62),(R Z4974 u87 87),Z7204⟩⟩,⟨⟨⟨Z158,(R (R Z7818 u116 116) u118 118),Z158,Z158⟩,Z1756,Z3739,Z5347⟩,⟨Z501,(R u45 Z2095 45),Z4428,(R Z5587 u91 91)⟩,⟨(R Z1010 u24 24),(R u109 Z2356 109),(R Z4838 u91 91),(R Z6801 u118 118)⟩,⟨Z1421,Z3451,Z5007,(R (R (R Z7443 u16 16) u80 80) u128 128)⟩⟩,⟨⟨Z261,Z1828,Z3868,(R (R Z5419 u87 87) u91 91)⟩,⟨(R Z591 u16 16),Z2186,(R Z4600 u107 107),(R Z5654 u91 91)⟩,⟨(R (R Z1169 u7 7) u24 24),(R Z2460 u16 16),(R Z4870 u107 107),(R Z6850 u116 116)⟩,⟨(R u29 Z1477 29),Z3540,Z5081,(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128)⟩⟩,⟨⟨Z297,(R (R Z1870 u104 104) u116 116),Z4012,Z5459⟩,⟨(R (R Z721 u77 77) u80 80),Z2279,(R Z4756 u91 91),(R Z5711 u107 107)⟩,⟨(R u29 Z1255 29),(R u113 Z2558 113),Z4941,(R (R (R Z6938 u16 16) u80 80) u104 104)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3594,(R Z5110 u87 87),(R Z7612 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7748 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u49 (R u1 Z1669 1) 49),Z3688,(R Z5159 u107 107)⟩,⟨Z471,(R (R u39 (R Z2002 u7 7) 39) u55 55),Z4280,(R Z5533 u87 87)⟩,⟨(R (R (R (R Z988 u67 67) u87 87) u91 91) u115 115),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z4816 u87 87),(R (R Z6779 u16 16) u80 80)⟩,⟨Z1359,Z3326,(R Z4985 u107 107),(R (R Z7398 u16 16) u80 80)⟩⟩,⟨⟨Z178,(R u39 Z1770 39),Z3760,Z5364⟩,⟨Z507,Z2151,(R Z4472 u91 91),Z5599⟩,⟨(R (R Z1091 u87 87) u117 117),(R u109 Z2362 109),(R (R Z4843 u91 91) u107 107),(R Z6812 u116 116)⟩,⟨Z1430,Z3456,Z5022,(R (R (R Z7447 u16 16) u80 80) u116 116)⟩⟩,⟨⟨Z275,Z1832,Z3876,(R Z5426 u87 87)⟩,⟨(R u75 Z600 75),(R (R Z2212 u11 11) u59 59),Z4656,(R Z5663 u91 91)⟩,⟨(R (R (R Z1173 u7 7) u24 24) u55 55),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R Z4889 u107 107),(R (R Z6858 u104 104) u118 118)⟩,⟨(R u93 Z1486 93),Z3564,Z5091,(R Z7495 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u67 67) 71) u87 87) u103 103),(R (R Z1920 u103 103) u117 117),Z4032,(R Z5475 u107 107)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2283,Z4786,Z5720⟩,⟨Z1309,Z2946,Z4953,Z6960⟩,⟨(R u93 Z1529 93),Z3616,(R Z5121 u107 107),(R (R Z7618 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7776 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3713,Z5318⟩,⟨Z486,(R u39 Z2035 39),Z4296,(R Z5544 u87 87)⟩,⟨Z993,(R u62 (R u45 Z2332 45) 62),(R Z4821 u87 87),(R (R Z6784 u16 16) u80 80)⟩,⟨(R (R Z1384 u11 11) u59 59),Z3339,(R Z4993 u91 91),(R (R (R Z7410 u16 16) u80 80) u128 128)⟩⟩,⟨⟨(R Z188 u67 67),Z1820,Z3764,Z5375⟩,⟨Z511,Z2159,Z4528,Z5610⟩,⟨(R Z1118 u24 24),(R u45 (R u39 Z2384 39) 45),Z4852,(R Z6833 u116 116)⟩,⟨(R u124 Z1455 124),Z3527,(R Z5042 u107 107),(R (R (R Z7453 u16 16) u80 80) u104 104)⟩⟩,⟨⟨Z288,Z1836,Z3881,(R Z5444 u91 91)⟩,⟨Z671,Z2244,(R Z4737 u87 87),(R Z5673 u91 91)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R u113 Z2520 113),Z4908,(R Z6868 u128 128)⟩,⟨(R u29 Z1501 29),Z3572,(R Z5096 u107 107),(R Z7546 u116 116)⟩⟩,⟨⟨(R (R (R Z377 u7 7) u16 16) u24 24),Z1940,Z4104,(R Z5494 u107 107)⟩,⟨Z894,(R u124 Z2287 124),Z4792,Z5754⟩,⟨Z1321,(R u124 Z2987 124),Z4957,(R (R Z7015 u104 104) u128 128)⟩,⟨(R Z1552 u126 126),Z3620,(R Z5129 u91 91),(R Z7691 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7797 u104 104) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1749,Z3721,(R Z5331 u87 87)⟩,⟨Z497,Z2045,Z4352,(R Z5554 u87 87)⟩,⟨Z1003,(R u45 Z2336 45),Z4829,Z6793⟩,⟨Z1415,Z3399,Z5002,(R (R (R Z7422 u16 16) u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1824,Z3847,Z5385⟩,⟨Z579,Z2177,Z4564,(R Z5619 u107 107)⟩,⟨(R u88 Z1122 88),Z2456,Z4861,Z6841⟩,⟨(R u29 Z1468 29),Z3533,(R Z5076 u91 91),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116)⟩⟩,⟨⟨Z293,(R Z1866 u104 104),Z3992,Z5454⟩,⟨Z696,Z2253,Z4746,(R Z5688 u91 91)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R u49 Z2530 49),Z4912,Z6908⟩,⟨(R u29 Z1505 29),Z3578,(R Z5104 u87 87),(R Z7582 u116 116)⟩⟩,⟨⟨(R u88 (R u71 Z382 71) 88),(R (R Z1971 u104 104) u118 118),Z4164,(R Z5512 u87 87)⟩,⟨Z927,(R u45 Z2299 45),Z4800,(R Z5796 u107 107)⟩,⟨Z1329,(R u124 (R u123 Z3088 123) 124),(R (R Z4967 u87 87) u91 91),(R (R Z7195 u16 16) u80 80)⟩,⟨Z1606,Z3675,Z5139,(R (R Z7718 u116 116) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14085 ok14085)
