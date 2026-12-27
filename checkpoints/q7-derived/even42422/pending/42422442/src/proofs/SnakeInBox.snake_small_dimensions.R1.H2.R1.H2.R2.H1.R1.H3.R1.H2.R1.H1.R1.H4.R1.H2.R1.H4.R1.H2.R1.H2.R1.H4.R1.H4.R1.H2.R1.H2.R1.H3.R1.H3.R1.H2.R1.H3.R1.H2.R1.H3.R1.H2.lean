import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s23028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954875276826345539) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 8265006135112823734324) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523123217) (lf 7305649325995941199894) (lf 44535523123217) (lf 44535523123217)) (lf 3211535)) (node (node (lf 11476787339) (lf 900819985864507408) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 7896125303430559924288) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 9076626843361478115376) (lf 761883) (lf 761883)) (lf 3375437)) (node (node (lf 1237015) (lf 819741998834958366) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 828739301008433164) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 116559171977232)) (node (node (lf 12148056197) (lf 9150485875051465343020) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 108861046964236) (lf 40136939708425) (lf 40136939708425)) (lf 16175145137) (lf 900827139937992756))) (node (node (node (lf 1597579) (lf 136347495546947) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 8265105214304626065460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 8560226081394077073430) (lf 132506252353741) (lf 132506252353741)) (lf 3195173)) (node (node (lf 43432789811215) (lf 963880277192015888) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617327796375) (lf 9150593972437638709312) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 114361557975096) (lf 6510338135) (lf 6510338135)) (lf 3539285)) (node (node (lf 819742003734659206) (lf 7822338308443889827870) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 76974940848136) (lf 864796144030826654) (lf 864796144030826654)) (lf 16712016103) (lf 810734798842003486)) (node (node (lf 8486322024707295297670) (lf 7527082325669036064814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 7231862345302922264590) (lf 114912455598217) (lf 114912455598217)) (lf 1745077) (lf 900827140072210486))) (node (node (node (lf 13221601413) (lf 1117024657037197379) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 7822320307239519846454) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 8781442902787499622436) (lf 46734814781461) (lf 46734814781461)) (lf 3522863)) (node (node (lf 9346855575561) (lf 1008923970718318608) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 1080976068271784012) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321425) (lf 135253084520516) (lf 15101321425) (lf 15101321425)) (lf 3309923)) (node (node (lf 221195) (lf 8855446048566051340318) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 9076680864566774104072) (lf 1613893) (lf 1613893)) (lf 1974477) (lf 1080950779504255006)) (node (node (lf 828759099600830600) (lf 8265006131814288850990) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 8781478919489890746382) (lf 44535388921925) (lf 44535388921925)) (lf 1117028512710705334) (lf 105558351306816))) (node (node (node (lf 13355786375) (lf 1080958476085461008) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 9150539923744552026166) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419007622332438) (lf 96768163708966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375425)) (node (node (lf 10134659219) (lf 7527055295275178770462) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 1080981565829988430) (lf 499763) (lf 499763)) (lf 7047258181) (lf 3441023)) (node (node (lf 15101075615) (lf 7379517379178834346028) (lf 15101075615) (lf 15101075615)) (node (lf 47833655336967) (lf 8781289767206029213708) (lf 47833655336967) (lf 47833655336967)) (lf 131957436235950) (lf 1116999921515298860)) (node (node (lf 24741897609229) (lf 8265105211006091182126) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 7305649324896429572116) (lf 936861435992506508) (lf 936861435992506508)) (lf 925793) (lf 918844280247222339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918479804039244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 8265042163909842763828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 91269531746326) (lf 53331750395977) (lf 53331750395977)) (lf 3457297)) (node (node (lf 1155085) (lf 1080963973643681808) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 954868679756595264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 108863462883376) (lf 680011) (lf 680011)) (lf 3490125)) (node (node (lf 2080563207) (lf 7379562407478526738462) (lf 2080563207) (lf 2080563207)) (node (lf 4228309039) (lf 792724797103849499) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 123151745310736)) (node (node (lf 56628540203047) (lf 963864884029276204) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 135249326424076) (lf 57729796874309) (lf 57729796874309)) (lf 1666396741031313458) (lf 98961281540148))) (node (node (node (lf 1089541) (lf 1080980469741125716) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 9150593965840568942644) (lf 1450033) (lf 1450033)) (node (lf 131956429430988) (lf 130851950936086) (lf 131956429430988) (lf 131956429430988)) (lf 3227943)) (node (node (lf 81604190059559036492267526) (lf 112155421147152) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802505322663) (lf 9150503904843137646664) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054863) (lf 130854232637496) (lf 6376054863) (lf 6376054863)) (lf 3359067)) (node (node (lf 963870386419851398) (lf 9150503881753393463326) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575609) (lf 78074452492296) (lf 12953575609) (lf 12953575609)) (lf 16175145161) (lf 900809546275553310)) (node (node (lf 11879637129) (lf 7084369475098456277038) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 8781388847497343172622) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 1008913531129298998))) (node (node (node (lf 1105927) (lf 819741997224149008) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 9150485880549023481910) (lf 16174686383) (lf 16174686383)) (node (lf 1531270608053633044) (lf 9076626836764408348708) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424565)) (node (node (lf 44531361898505) (lf 1117015860944044048) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 8855392030659290234956) (lf 8120639541) (lf 8120639541)) (node (lf 843843) (lf 127556637229126) (lf 843843) (lf 843843)) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 7084333445201925619756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 9076734907762302648328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131957100478636) (lf 1116999920575774750)) (node (node (lf 1044936280432230536) (lf 918829986730311726) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12249052440094493458444) (lf 8781541969884674048014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 66528440295481) (lf 963875879145463872))) (node (node (node (lf 11208417415) (lf 954858784151683088) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 8855446061760190873654) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 107763280150566) (lf 118211661586583) (lf 118211661586583)) (lf 3522881)) (node (node (lf 14161207443) (lf 8855220868584682405918) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 1117024657037197390) (lf 417835) (lf 417835)) (lf 7449944167) (lf 86865915133968)) (node (node (lf 319523) (lf 8855256905078282829868) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 6493992581253686394892) (lf 127008023060679) (lf 127008023060679)) (lf 62129856913489) (lf 900815593925050414)) (node (node (lf 11068262641749675245580) (lf 9150593962542034059310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 61028197523471) (lf 7305739396888977145876) (lf 61028197523471) (lf 61028197523471)) (lf 8121098305) (lf 954873077803057219)))) (node (node (node (node (lf 1335429) (lf 116559171977294) (lf 1335429) (lf 1335429)) (node (lf 97318524510375) (lf 8265060178308352278580) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418129) (lf 8560081966206000955414) (lf 62127843418129) (lf 62127843418129)) (lf 3490073)) (node (node (lf 11610988683) (lf 105558351282192) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957927) (lf 1116998268757852224) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 130853695766576) (lf 1827027) (lf 1827027)) (lf 3457359)) (node (node (lf 5838921751) (lf 7896071241543333707806) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 13153894427) (lf 516143) (lf 516143)) (lf 13282160193960349040712) (lf 131954482479120)) (node (node (lf 12282355879) (lf 8855392013067104190508) (lf 12282355879) (lf 12282355879)) (node (lf 12101424440460528091144) (lf 8781316789903305113614) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16577880243) (lf 1008905279020490804))) (node (node (node (lf 2483200005) (lf 1080981571400237142) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622097) (lf 864791189248278582) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 6789149506826970382372) (lf 5839167571) (lf 5839167571)) (lf 3391789)) (node (node (lf 81605370723245044522893318) (lf 117653516173328) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076626847213796245654) (lf 1117002666804363336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6375989279) (lf 108864805060676) (lf 6375989279) (lf 6375989279)) (lf 3539291)) (node (node (lf 3825377289) (lf 1116979577060179998) (lf 3825377289) (lf 3825377289)) (node (lf 565315) (lf 7674638242969750470664) (lf 565315) (lf 565315)) (lf 1958123) (lf 86866653634590)) (node (node (lf 11879620745) (lf 7896026214343152943150) (lf 11879620745) (lf 11879620745)) (node (lf 1044949476249731208) (lf 6789194530728616263694) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 136905775440087) (lf 1116999922186387510))) (node (node (node (lf 2617368583) (lf 1008893184392282128) (lf 2617368583) (lf 2617368583)) (node (lf 1080969475564880044) (lf 8855355989767643299894) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916693) (lf 108862657576996) (lf 14295916693) (lf 14295916693)) (lf 3408183)) (node (node (lf 44533509398541) (lf 7084324430306089467934) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526455) (lf 9150548943038434689100) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547)) (lf 3424633)) (node (node (lf 10671546511) (lf 8264925065921484406828) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 5534662810227242549260) (lf 112713432342661) (lf 112713432342661)) (lf 62129856700463) (lf 864785697394393132)) (node (node (lf 11745468587) (lf 9150503890549486485550) (lf 11745468587) (lf 11745468587)) (node (lf 14027432139) (lf 9076734911060837531662) (lf 14027432139) (lf 14027432139)) (lf 16712130745) (lf 1008913531800387648))) (node (node (node (lf 4899086345) (lf 1116988373152940048) (lf 4899086345) (lf 4899086345)) (node (lf 11363464594523139899412) (lf 900825483825446976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951430) (lf 127554489745446) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227973)) (node (node (lf 5704687637) (lf 7527082316872943042590) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 9150593983432754987092) (lf 1564851) (lf 1564851)) (lf 7449927719) (lf 105564055535632)) (node (node (lf 1466531) (lf 864785691690139692) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 6789149493632830849036) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7584161841) (lf 1008901980485607470)) (node (node (lf 97318390292621) (lf 7527091336166825705524) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 108861583835156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3219847) (lf 1080973872671359048)))) (node (node (node (node (lf 1335431) (lf 131952334995534) (lf 1335431) (lf 1335431)) (node (lf 131404458746023) (lf 1080962874132250676) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192721) (lf 107762206408726) (lf 62128917192721) (lf 62128917192721)) (lf 3473695)) (node (node (lf 13758734477) (lf 1080969471201902608) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 8265105220901695832128) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 8560172056890246201400) (lf 6510321749) (lf 6510321749)) (lf 3391829)) (node (node (lf 118208171532435) (lf 7896107270340352737310) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575583) (lf 5239505895649074839560) (lf 12953575583) (lf 12953575583)) (lf 136905372803303) (lf 774708756708950046)) (node (node (lf 15503646887) (lf 8855446056262632734764) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 8781325797102559870990) (lf 128107132035271) (lf 128107132035271)) (lf 1990869) (lf 1080971125033140276))) (node (node (node (lf 10000343173) (lf 1117015863829921888) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 8855301946572114755638) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 6789194542823244169252) (lf 14430134419) (lf 14430134419)) (lf 3359023)) (node (node (lf 86871016292486) (lf 963886874261880848) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 9150593976835685220424) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 8781587035567761784900) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 153935386165256) (lf 9150539910550412492830) (lf 153935386165256) (lf 153935386165256)) (node (lf 1614019) (lf 101164197019656) (lf 1614019) (lf 1614019)) (lf 1974507) (lf 1008895937332641822)) (node (node (lf 12416589961) (lf 7527136368864564609070) (lf 12416589961) (lf 12416589961)) (node (lf 13758980235) (lf 9076590795872761413646) (lf 13758980235) (lf 13758980235)) (lf 1117028513516142806) (lf 918839888039215168))) (node (node (node (lf 4765048839) (lf 864785690750451728) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 1080963973643878454) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 127554355527716) (lf 65426780905495) (lf 65426780905495)) (lf 3391803)) (node (node (lf 10035389090457605750796) (lf 8855211861385427648542) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 136902151184565) (lf 963886874261880910) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925283) (lf 135255903092846) (lf 1925283) (lf 1925283)) (lf 3416479)) (node (node (lf 14966579343) (lf 7896017206044386557996) (lf 14966579343) (lf 14966579343)) (node (lf 954875284410613892) (lf 7231763265011608305676) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192058031) (lf 1008913530458210348)) (node (node (lf 15772016811) (lf 1116988373153202222) (lf 15772016811) (lf 15772016811)) (node (lf 14027432133) (lf 6789077440436839301140) (lf 14027432133) (lf 14027432133)) (lf 1720439936224313406) (lf 1116998271643877440))) (node (node (node (lf 1006739467) (lf 1008905279020367888) (lf 1006739467) (lf 1006739467)) (node (lf 12148056213) (lf 8855337980866691924032) (lf 12148056213) (lf 12148056213)) (node (lf 1108007568553853078) (lf 7674674293757002055728) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293511)) (node (node (lf 12147925125) (lf 9150395795362336374814) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 9150666042126304673878) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 112161125400592)) (node (node (lf 10773348923200854310916) (lf 8855301941074556616748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 7674674273965792755724) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194321) (lf 1116999921649516590)) (node (node (lf 11611185293) (lf 7379562419573154644020) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412365) (lf 135249863294996) (lf 53331750412365) (lf 53331750412365)) (lf 3482023) (lf 1117002666804314179))))) (node (node (node (node (node (lf 548869) (lf 963882476215304259) (lf 548869) (lf 548869)) (node (lf 61026184060943) (lf 8855301945472603127860) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 90170020102166) (lf 62128917192783) (lf 62128917192783)) (lf 3244303)) (node (node (lf 13624270987) (lf 918834384642424848) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 8265060184905422045248) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 107763951239216) (lf 778323) (lf 778323)) (lf 3391821)) (node (node (lf 2080563219) (lf 8264961087021922041886) (lf 2080563219) (lf 2080563219)) (node (lf 4362592303) (lf 9395462156) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 116553870237712)) (node (node (lf 810742502000967812) (lf 7822338316140471222316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 114358605185036) (lf 57729796874311) (lf 57729796874311)) (lf 16174948529) (lf 918833290969448500))) (node (node (node (lf 1335443) (lf 136352529055822) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 8855401024664405458996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353737) (lf 8781587010278994346006) (lf 132506252353737) (lf 132506252353737)) (lf 3326245)) (node (node (lf 43433863553039) (lf 1008916274136809488) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418983) (lf 9150666030031676768320) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338127) (lf 8560226100085774745656) (lf 6510338127) (lf 6510338127)) (lf 3359063)) (node (node (lf 963857191810515078) (lf 7896125284738862252062) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 6493893499862860808200) (lf 1581121) (lf 1581121)) (lf 15638257865) (lf 819744752982736926)) (node (node (lf 12416508069) (lf 8264952088618760306734) (lf 12416508069) (lf 12416508069)) (node (lf 128106595131529) (lf 7305649321597894688782) (lf 128106595131529) (lf 128106595131529)) (lf 136355683926196) (lf 100066497511478))) (node (node (node (lf 11074183301) (lf 1117024662070427760) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 7896107283534492270646) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531274456545771588) (lf 9076590807967389319204) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3178801)) (node (node (lf 26939175854093) (lf 1080981565829988368) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 1117004865827618892) (lf 8120639543) (lf 8120639543)) (node (lf 15101313232) (lf 114362497499206) (lf 15101313232) (lf 15101313232)) (lf 3178857)) (node (node (lf 1220749) (lf 9150593953745941037086) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 108860778528776) (lf 46734412161093) (lf 46734412161093)) (lf 1974445) (lf 1080971123556745246)) (node (node (lf 1044936280432230564) (lf 8855301942174068244526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388872717) (lf 107761669537806) (lf 44535388872717) (lf 44535388872717)) (lf 1112522164304265398) (lf 107215269249088))) (node (node (node (lf 10134610055) (lf 1116987273641295888) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8265105215404137693238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 7674674288259443916838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408193)) (node (node (lf 12013707411) (lf 7822203200455068467230) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 1117010363385823310) (lf 499755) (lf 499755)) (lf 7047258149) (lf 3473791)) (node (node (lf 1843393) (lf 7527091331768779194412) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 6789077436038792790028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407344877742) (lf 810743601377476654)) (node (node (lf 26941055082509) (lf 8855401021365870575662) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806791) (lf 90169885884436) (lf 61028331806791) (lf 61028331806791)) (lf 925761) (lf 918844288233209928)))) (node (node (node (node (lf 1106053) (lf 1080976071694614604) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 8855337974269622157364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388905489) (lf 6789194535126662774806) (lf 44535388905489) (lf 44535388905489)) (lf 3375385)) (node (node (lf 24740152582149) (lf 1116992771199516688) (lf 24740152582149) (lf 24740152582149)) (node (lf 93696104730989123407855638) (lf 963875879145553984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 114361021104176) (lf 679963) (lf 679963)) (lf 3539277)) (node (node (lf 3691241495) (lf 7527136360068471586846) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 828759092217905179) (lf 4228309023) (lf 4228309023)) (lf 9076870068535266164902) (lf 123158389325840)) (node (node (lf 10846928735012479320070) (lf 1008900880974069804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 6493920524759159963662) (lf 44535120437257) (lf 44535120437257)) (lf 2023667) (lf 954862087988478004))) (node (node (node (lf 1409392645) (lf 1080980466318344259) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 9150666023434607001652) (lf 35737416622125) (lf 35737416622125)) (node (lf 131956429430984) (lf 135249997512726) (lf 131956429430984) (lf 131956429430984)) (lf 3309863)) (node (node (lf 81605370651179753903570950) (lf 963882476215304208) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135801968320663) (lf 963880277192065096) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 135252279214136) (lf 778327) (lf 778327)) (lf 3391835)) (node (node (lf 1543675913) (lf 963857187447881758) (lf 1543675913) (lf 1543675913)) (node (lf 12953575601) (lf 81372987424776) (lf 12953575601) (lf 12953575601)) (lf 16712016073) (lf 900806791725080606)) (node (node (lf 12416508041) (lf 7379517380278345973806) (lf 12416508041) (lf 12416508041)) (node (lf 8560226109437932765320) (lf 6494001589552452780046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986667575) (lf 1080963977066709046))) (node (node (node (lf 2617319431) (lf 864777994168942608) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607919) (lf 7822338321638029361206) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544200348022960848916) (lf 7305793448880598712356) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3473717)) (node (node (lf 44533509398543) (lf 1117024657037197328) (lf 44533509398543) (lf 44533509398543)) (node (lf 8120705081) (lf 9150539935839179931724) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 130855172161606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359091)) (node (node (lf 10551960982613777399830) (lf 7527055302971760164908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 127552476479496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 783720904101576748)) (node (node (lf 1044936280432214152) (lf 7822338317239982850094) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12249052438445024641036) (lf 9076689875064563744782) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8121032761) (lf 1008911876090232867))) (node (node (node (lf 13355901063) (lf 963865983540641808) (lf 13355901063) (lf 13355901063)) (node (lf 11363464596172608782372) (lf 9150593966940080570422) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164759) (lf 108862791794726) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 14161436819) (lf 9150368773764572102686) (lf 14161436819) (lf 14161436819)) (node (lf 417819) (lf 8265105231896812109908) (lf 417819) (lf 417819)) (lf 7047274567) (lf 94568939094032)) (node (node (lf 1351843) (lf 9150404810258172526636) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 6789140486433576091660) (lf 118210990497927) (lf 118210990497927)) (lf 7584211025) (lf 900827139535339566)) (node (node (lf 11068316686594672508940) (lf 9150666020136072118318) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100949364644900102929465414) (lf 7674674278363839266836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584096321) (lf 963880277192015939)))) (node (node (node (node (lf 1597573) (lf 116553870327875) (lf 1597573) (lf 1597573)) (node (lf 131403519221931) (lf 8855355988668131672116) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192777) (lf 9076590800270807924758) (lf 62128917192777) (lf 62128917192777)) (lf 3359007)) (node (node (lf 13758472331) (lf 954868679756480528) (lf 13758472331) (lf 13758472331)) (node (lf 101717107957911) (lf 7896161332227578953792) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 135251742343216) (lf 1827019) (lf 1827019)) (lf 3539279)) (node (node (lf 47830836371475) (lf 8265006123018195828766) (lf 47830836371475) (lf 47830836371475)) (node (lf 516127) (lf 13288128539) (lf 516127) (lf 516127)) (lf 13282196222757368004680) (lf 136350381572112)) (node (node (lf 11745419399) (lf 8265105209906579554348) (lf 11745419399) (lf 11745419399)) (node (lf 12101532530700077023240) (lf 6493929531958414721038) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16309182643) (lf 1008913530995081268))) (node (node (node (lf 4630683653) (lf 1080987066810892384) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446959) (lf 7822284278442500816950) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 7231871364596804927524) (lf 14430150867) (lf 14430150867)) (lf 3440941)) (node (node (lf 96217938911371) (lf 123151745400848) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 8265096218100487585864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 9076689904751377694788) (lf 778271) (lf 778271)) (lf 3318163)) (node (node (lf 1261038683465875464) (lf 7896161313535881281566) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (lf 1925323) (lf 954852741804097566)) (node (node (lf 12416491657) (lf 8264961095818015064110) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 7674638246268285353998) (lf 1663051) (lf 1663051)) (lf 136905775440055) (lf 900825489529700416))) (node (node (node (lf 4764852231) (lf 1080950779503951888) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 9150503894947532996662) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 8560181053094384680996) (lf 14295802005) (lf 14295802005)) (lf 3424567)) (node (node (lf 44533509398537) (lf 7527046288075924013086) (lf 44533509398537) (lf 44533509398537)) (node (lf 136902151184567) (lf 8855446073854818779212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892515) (lf 135253889826896) (lf 1892515) (lf 1892515)) (lf 3449251)) (node (node (lf 12819095703) (lf 8855220876281263800364) (lf 12819095703) (lf 12819095703)) (node (lf 954875284611965122) (lf 6051171644292049518604) (lf 954875284611965122) (lf 954875284611965122)) (lf 7449960495) (lf 900827139401121836)) (node (node (lf 11611234443) (lf 963865983540903982) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 127552879132686) (lf 114912724082829) (lf 114912724082829)) (lf 16712016057) (lf 1080969474624847936))) (node (node (node (lf 13490004103) (lf 864790088797028368) (lf 13490004103) (lf 13490004103)) (node (lf 12416622771) (lf 7822320312737077985344) (lf 12416622771) (lf 12416622771)) (node (lf 999917328870719638) (lf 130853024677926) (lf 999917328870719638) (lf 999917328870719638)) (lf 3342661)) (node (node (lf 12147925139) (lf 7896017198347805163550) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 9150666041026793046100) (lf 1564843) (lf 1564843)) (lf 7986798663) (lf 105557613084688)) (node (node (lf 1351717) (lf 7822284272944942678060) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 6789194529629104635916) (lf 963880284776317062) (lf 963880284776317062)) (lf 62129454063665) (lf 1008913530592428078)) (node (node (lf 11879686315) (lf 8264961099116549947444) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644899552838074382) (lf 114359142055956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3293443) (lf 1080973869248479299)))) (node (node (node (node (lf 1597575) (lf 131948912164931) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1116991671688085556) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298487368) (lf 108861718052886) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3490079)) (node (node (lf 918828891447050372) (lf 1116998268757737488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 8855401031261475225664) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 7674737348549831868472) (lf 6510321741) (lf 6510321741)) (lf 3424597)) (node (node (lf 100615985488007) (lf 8265042151815214858270) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 6493884492663606050824) (lf 12819292335) (lf 12819292335)) (lf 132506789404873) (lf 774706001822973982)) (node (node (lf 15503515783) (lf 9150593961442522431532) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 9076473702282449567758) (lf 114912455614601) (lf 114912455614601)) (lf 1990837) (lf 1116999922052169780))) (node (node (node (lf 11074084997) (lf 1117015860944044099) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672337) (lf 9150449851752004452406) (lf 62125695672337) (lf 62125695672337)) (node (lf 16309182611) (lf 7231916400593078714404) (lf 16309182611) (lf 16309182611)) (lf 3408175)) (node (node (lf 95667109314694) (lf 1008922871206674448) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 9150666034429723279432) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 9076734940747651481668) (lf 1843297) (lf 1843297)) (lf 3473761)) (node (node (lf 153935386148872) (lf 8265105202209998159902) (lf 153935386148872) (lf 153935386148872)) (node (lf 1630403) (lf 8560117987306438590472) (lf 1630403) (lf 1630403)) (lf 16175161517) (lf 1008893184392585246)) (node (node (lf 15637881009) (lf 864786791201767470) (lf 15637881009) (lf 15637881009)) (node (lf 15772246155) (lf 7305739393590442262542) (lf 15772246155) (lf 15772246155)) (lf 1117028513516142774) (lf 918839882200670272))) (node (node (node (lf 9597689991) (lf 900814488306286608) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 1116992771199713334) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 135250937036836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506491)) (node (node (lf 10035389090457605750792) (lf 9150359766565317345310) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16711622837) (lf 1080980466318344270) (lf 16711622837) (lf 16711622837)) (lf 1990851) (lf 3359103)) (node (node (lf 999903581552427150) (lf 8264952087519248678956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 7674485122781442850828) (lf 1630279) (lf 1630279)) (lf 131957436268774) (lf 1080958479508570156)) (node (node (lf 8633859947400709554314) (lf 8265096203806836424750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 82473304375316) (lf 114912724033677) (lf 114912724033677)) (lf 991345) (lf 1116998268757762112))) (node (node (node (lf 9597722763) (lf 1080962874132037648) (lf 9597722763) (lf 9597722763)) (node (lf 828761849185206420) (lf 9150485886046581620800) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 101166881374256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342663)) (node (node (lf 14295408773) (lf 7084369466302363254814) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 9150666047623862812768) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 112155286855696)) (node (node (lf 10773348927598900822020) (lf 9150449846254446313516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 101164465455116) (lf 1646665) (lf 1646665)) (lf 16175194289) (lf 819754099167117364)) (node (node (lf 792728653582860428) (lf 7527136372163099492404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 6125057705276382412822) (lf 62127843434573) (lf 62127843434573)) (lf 3547567) (lf 1117002671837872200))))) (node (node (node (node (node (lf 155659) (lf 1008918477656555596) (lf 155659) (lf 155659)) (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 8560027923010472411158) (lf 53331750412305) (lf 53331750412305)) (lf 3375377)) (node (node (lf 13624500363) (lf 963870381587218448) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 8855355995265201438784) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 8781532981377116962864) (lf 778315) (lf 778315)) (lf 3440973)) (node (node (lf 3691175955) (lf 8855256897381701435422) (lf 3691175955) (lf 3691175955)) (node (lf 4362592287) (lf 1044912086343442444) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 117653516083216)) (node (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8781587004781436207116) (lf 44535120453641) (lf 44535120453641)) (lf 132506789224625) (lf 918833285130903604))) (node (node (node (lf 1597587) (lf 1008922871206674499) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 9150548929844295155764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329734856) (lf 9076734915458884042774) (lf 123159329734856) (lf 123159329734856)) (lf 3162407)) (node (node (lf 25840603750411) (lf 1080973869248479248) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418967) (lf 918844280381472840) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 9076734934150581715000) (lf 794719) (lf 794719)) (lf 3424599)) (node (node (lf 963870386419851410) (lf 8265060166213724373022) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543153) (lf 6789041405042750504968) (lf 4362543153) (lf 4362543153)) (lf 136905372803273) (lf 864780749256523806)) (node (node (lf 11208532105) (lf 8855247898978539700270) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 90169483231246) (lf 128107132035209) (lf 128107132035209)) (lf 2023543) (lf 1008906383028650038))) (node (node (node (lf 13221666949) (lf 774706000279355408) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 8265042165009354391606) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544200348022960848916) (lf 7305739405685070168100) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3375413)) (node (node (lf 44531361898509) (lf 1117010363385823248) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 7896161338824648720460) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 8781587036667273412678) (lf 843877) (lf 843877)) (lf 3211625)) (node (node (lf 1212556) (lf 9150666011339979096094) (lf 1212556) (lf 1212556)) (node (lf 55531042086981) (lf 9076689871766028861448) (lf 55531042086981) (lf 55531042086981)) (lf 16174915757) (lf 1116982328389730334)) (node (node (lf 1044931881714614408) (lf 9150449847353957941294) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249052440094493458500) (lf 8781532962685419290638) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 2039929) (lf 954868685058244672))) (node (node (node (lf 11208351879) (lf 864786790262095888) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 101166210285606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3440961)) (node (node (lf 14161191059) (lf 7895990176750040891422) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 1080987063388209230) (lf 516147) (lf 516147)) (lf 6778560549) (lf 3506559)) (node (node (lf 15033958558) (lf 7896026213243641315372) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821732469624815622) (lf 82472767504396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974385) (lf 819750800632234030)) (node (node (lf 90671650296583557193433100) (lf 9150548926545760272430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 6789194534027151147028) (lf 44535523106831) (lf 44535523106831)) (lf 794689) (lf 109956397858883)))) (node (node (node (node (lf 1138821) (lf 1080976068271767619) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122137102) (lf 7822338320538517733428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 7674638250666331865110) (lf 62128917192781) (lf 62128917192781)) (lf 3408153)) (node (node (lf 42334217707533) (lf 900825483422728208) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104703966975552176150) (lf 1008911876090347584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 614427) (lf 8781587024572645507120) (lf 614427) (lf 614427)) (lf 3359055)) (node (node (lf 5838725143) (lf 864777995108745246) (lf 5838725143) (lf 5838725143)) (node (lf 516151) (lf 1107982273275625499) (lf 516151) (lf 516151)) (lf 1908841) (lf 131952334995472)) (node (node (lf 10847144907794593103878) (lf 1116987273641574444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 6789068429939049660430) (lf 57729259970569) (lf 57729259970569)) (lf 1990867) (lf 963869287243235380))) (node (node (node (lf 2483134469) (lf 1008923970718318659) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365777) (lf 7379562420672666271798) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080987069898653896) (lf 8781695096670051434518) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3326247)) (node (node (lf 81605370723237347941498886) (lf 1080976068271767568) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010591510958326464662) (lf 1008916274136858696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 9076843020541638803512) (lf 6376054815) (lf 6376054815)) (lf 3440987)) (node (node (lf 3825393685) (lf 1008893184392675358) (lf 3825393685) (lf 3825393685)) (node (lf 12953526449) (lf 82472499068936) (lf 12953526449) (lf 12953526449)) (lf 1117024664621465800) (lf 900827138461597726)) (node (node (lf 15637880999) (lf 7527091332868290822190) (lf 15637880999) (lf 15637880999)) (node (lf 1044945627757707400) (lf 6789149494732342476814) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775538391) (lf 1080971125167358006))) (node (node (node (lf 4764803079) (lf 900806791724777488) (lf 4764803079) (lf 4764803079)) (node (lf 12953460909) (lf 7896125297933001785398) (lf 12953460909) (lf 12953460909)) (node (lf 1531274456545656852) (lf 107763145932836) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3506485)) (node (node (lf 26939175837705) (lf 6420241643651337650206) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719541) (lf 8265105227498765598796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925351) (lf 135253218738246) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 783720898397323308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 130851011411976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584211023) (lf 810742501865848876)) (node (node (lf 1400875) (lf 8265060175009817395246) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493409292) (lf 114358739402766) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1693419988264484920) (lf 1008911880586788928))) (node (node (node (lf 13356032135) (lf 1008901980485435408) (lf 13356032135) (lf 13356032135)) (node (lf 11363464596172608782356) (lf 9150666024534118629430) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653068487) (lf 114360350015526) (lf 135804653068487) (lf 135804653068487)) (lf 3178821)) (node (node (lf 945853788350218387) (lf 6715425577628246376478) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 352283) (lf 8855401042256591503444) (lf 352283) (lf 352283)) (lf 7047274535) (lf 98966985670672)) (node (node (lf 1368227) (lf 7379562415175108132908) (lf 1368227) (lf 1368227)) (node (lf 127007083520135) (lf 7305649320498383061004) (lf 127007083520135) (lf 127007083520135)) (lf 7584210993) (lf 95668451000366)) (node (node (lf 11068316684945203691532) (lf 7084369478396991160372) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100948774286038799349235726) (lf 101165002326036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162371) (lf 1008916274136809539)))) (node (node (node (node (lf 1138823) (lf 117653516173379) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 963869282075787316) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 101165136543766) (lf 53331750363153) (lf 53331750363153)) (lf 3408159)) (node (node (lf 11610988677) (lf 963875879145439248) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669491) (lf 8265096213702441074752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728715) (lf 7674728341350577111096) (lf 1728715) (lf 1728715)) (lf 3178833)) (node (node (lf 47832447049751) (lf 8855301933377975222302) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 1071971067906097179) (lf 12953575607) (lf 12953575607)) (lf 13282196226605860044872) (lf 136347495456784)) (node (node (lf 15503581351) (lf 8855401020266358947884) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 6789077437138304417806) (lf 128106595147973) (lf 128106595147973)) (lf 2040051) (lf 1080962877555081268))) (node (node (node (lf 4630814725) (lf 1080987063388209219) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688721) (lf 7896071254737473241142) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916691) (lf 7305658340891777351716) (lf 14295916691) (lf 14295916691)) (lf 3457325)) (node (node (lf 96217938911367) (lf 131948912164880) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8855392028460266979400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431)) (lf 3375457)) (node (node (lf 153933104447496) (lf 8265096195010743402526) (lf 153933104447496) (lf 153933104447496)) (node (lf 614467) (lf 7231952413996934955016) (lf 614467) (lf 614467)) (lf 1925291) (lf 954849988058832926)) (node (node (lf 15637880997) (lf 9150404811357684154414) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 96766553096206) (lf 5302231115) (lf 5302231115)) (lf 136905775308983) (lf 900825483422752832))) (node (node (node (lf 2617434119) (lf 1116979577059786768) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 963870381587415094) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 8781541981979301953572) (lf 117112082825364) (lf 117112082825364)) (lf 3522871)) (node (node (lf 10035244958226898321416) (lf 7895981169550786134046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16711622839) (lf 9150593979034708475980) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 130857453863016) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 14966579351) (lf 7084360466799689891884) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 6124958620587021942796) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449731119) (lf 1008900885470511148)) (node (node (lf 15772000427) (lf 1008901980485697582) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 130851414065166) (lf 112713566560397) (lf 112713566560397)) (lf 136905708339384) (lf 1080969471201927232))) (node (node (node (lf 13490004101) (lf 918833285130780688) (lf 13490004101) (lf 13490004101)) (node (lf 12148170901) (lf 7896107289032050409536) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951382) (lf 135251071254566) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162439)) (node (node (lf 14295408787) (lf 8264952079822667284510) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 8855446079352376918102) (lf 1466539) (lf 1466539)) (lf 6912794663) (lf 109962102112272)) (node (node (lf 29140078338053) (lf 7896071249239915102252) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 7674638245168773726220) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7583965233) (lf 1080959579020197934)) (node (node (lf 11611234445) (lf 8855256909476329340980) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 8781587009179482718228) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 1080973874818842696)))) (node (node (node (node (lf 1204363) (lf 131954482479182) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 8265096207105371308084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 9076689879462610255894) (lf 123709085556937) (lf 123709085556937)) (lf 3522847)) (node (node (lf 1171471) (lf 918844280247222288) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9150548936441364922432) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 108863999754296) (lf 6241820749) (lf 6241820749)) (lf 3473749)) (node (node (lf 118208171532423) (lf 8855337962174994251806) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 6789032397843495747592) (lf 12819292319) (lf 12819292319)) (lf 16175145191) (lf 783715955963707422)) (node (node (lf 127005875364007) (lf 9150666019036560490540) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 6125057700878335901710) (lf 128106595147913) (lf 128106595147913)) (lf 2040021) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 1117015865977405536) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446929) (lf 7527172402059630149686) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929188018558074372242) (lf 7305703376888051138596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3457327)) (node (node (lf 95668115988618) (lf 1080980466318344208) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279136309) (lf 963882476215320652) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321745) (lf 127556503011396) (lf 6510321745) (lf 6510321745)) (lf 3514795)) (node (node (lf 253979) (lf 8855401012569777553438) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 9076626821371245559816) (lf 1663171) (lf 1663171)) (lf 1925325) (lf 1008913529518686238)) (node (node (lf 15637815433) (lf 7822284274044454305838) (lf 15637815433) (lf 15637815433)) (node (lf 1053954476615417994) (lf 7674674275065304383502) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1117028513516011702) (lf 105558351282211))) (node (node (node (lf 10134560903) (lf 963864884028997648) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 6789194543922755797030) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522875)) (node (node (lf 10035389090457605734408) (lf 7084333437505344225310) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16711688377) (lf 1117009263874179150) (lf 16711688377) (lf 16711688377)) (lf 1990819) (lf 3383707)) (node (node (lf 1581215) (lf 8855247897879028072492) (lf 1581215) (lf 1581215)) (node (lf 47834058006599) (lf 78074720927756) (lf 47834058006599) (lf 47834058006599)) (lf 1080995317913796782) (lf 1080971124496269356)) (node (node (lf 1417261) (lf 8855392014166615818286) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 8559964871516177481748) (lf 14027432077) (lf 14027432077)) (lf 991329) (lf 1116999922857476160))) (node (node (node (lf 11476770955) (lf 1116991671687872528) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 918839882334961728) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 8560118009296671146032) (lf 761939) (lf 761939)) (lf 3375433)) (node (node (lf 14295670933) (lf 7379517371482252951582) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 9127026696) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 10939383824)) (node (node (lf 12148121765) (lf 8265042159511796252716) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 9076626823570268815372) (lf 44535120453701) (lf 44535120453701)) (lf 132507192074449) (lf 864790095440904244)) (node (node (lf 1433647) (lf 864790089736650804) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 6493992586751244533782) (lf 44535523155985) (lf 44535523155985)) (lf 3195149) (lf 112161125417036))))) (node (node (node (node (node (lf 548875) (lf 1008918473160097859) (lf 548875) (lf 548875)) (node (lf 91276186993368266130636814) (lf 900818886755680308) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434513) (lf 7674593214670058078230) (lf 62127843434513) (lf 62127843434513)) (lf 3408145)) (node (node (lf 909820592747806859) (lf 1008906378532012048) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93694038668630720082395158) (lf 9150503900445091135552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 7674737344151785357360) (lf 778267) (lf 778267)) (lf 3457357)) (node (node (lf 5838659603) (lf 9150404802561591132190) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 828743699054944276) (lf 532543) (lf 532543)) (lf 16577781927) (lf 123156241842192)) (node (node (lf 30239724199943) (lf 9150503889449974857772) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 127552744914956) (lf 57729259986953) (lf 57729259986953)) (lf 1085498367650955440) (lf 98966985883700))) (node (node (node (lf 7158066364012550996100) (lf 1008922877850550356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 8855446060660679245876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757064) (lf 127553416003606) (lf 131955422757064) (lf 131955422757064)) (lf 3211559)) (node (node (lf 43433863667727) (lf 1117002666804314128) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 8855355999663247949896) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 127555697705016) (lf 6510338079) (lf 6510338079)) (lf 3539287)) (node (node (lf 963870385950048390) (lf 8855355976573503766558) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568176) (lf 7674485120582419595272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16712081641) (lf 864777994370547742)) (node (node (lf 15637733541) (lf 9150395804158429397038) (lf 15637733541) (lf 15637733541)) (node (lf 1044949476249747652) (lf 8560027918612425900046) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8121147479) (lf 1008906378532118582))) (node (node (node (lf 13221798021) (lf 783713199668314128) (lf 13221798021) (lf 13221798021)) (node (lf 12953460911) (lf 8855337975369133785142) (lf 12953460911) (lf 12953460911)) (node (lf 1531274456545771540) (lf 101166076067876) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3391797)) (node (node (lf 26939175854089) (lf 1080987063388209168) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023605) (lf 8265096220299510841420) (lf 66524816023605) (lf 66524816023605)) (node (lf 827459) (lf 9076734941847163109446) (lf 827459) (lf 827459)) (lf 3391851)) (node (node (lf 1302559) (lf 6715398563727063498796) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 114358336749576) (lf 46734412128261) (lf 46734412128261)) (lf 1679533) (lf 1116979577060089886)) (node (node (lf 1044936279761125512) (lf 8265042160611307880494) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12248998395249496195084) (lf 108861181181966) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8121147449) (lf 954868679756505152))) (node (node (node (lf 13355835527) (lf 95662746484752) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 9150548930943806783542) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 9076626837863919976486) (lf 135804116164807) (lf 135804116164807)) (lf 3473729)) (node (node (lf 12013723795) (lf 8264925058224903012382) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 1117015860944044110) (lf 516123) (lf 516123)) (lf 1892455) (lf 89620801110032)) (node (node (lf 303139) (lf 8264961094718503436332) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 6125057699778824273932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584211049) (lf 864786796906020910)) (node (node (lf 11068316686594672508964) (lf 8855446057362144362542) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 61028331806735) (lf 96766955749396) (lf 61028331806735) (lf 61028331806735)) (lf 8121098337) (lf 109964249645128)))) (node (node (node (node (lf 1204357) (lf 1117004865827602499) (lf 1204357) (lf 1204357)) (node (lf 91277957943849737030778894) (lf 7896125296833490157620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 96767089967126) (lf 53331750395921) (lf 53331750395921)) (lf 3424537)) (node (node (lf 9887797105876965343236) (lf 918839882200645648) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407757334) (lf 1080969471202017344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287955020955674) (lf 127555160834096) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408207)) (node (node (lf 3691175943) (lf 7822284265248361283614) (lf 3691175943) (lf 3691175943)) (node (lf 4228243487) (lf 1071957873766367259) (lf 4228243487) (lf 4228243487)) (lf 108807751488355205487820872) (lf 131948912074768)) (node (node (lf 10847144912192639614982) (lf 8265096202707324796972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 81373390077966) (lf 57729796874249) (lf 57729796874249)) (lf 1990835) (lf 1008905283517022260))) (node (node (node (lf 4630618117) (lf 1080981565829988419) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 7527136373262611120182) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 6494001601647080685604) (lf 1728595) (lf 1728595)) (lf 3375405)) (node (node (lf 81605370723245044590043142) (lf 1117004865827602448) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9076653869361651925158) (lf 1080973869248528456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 9076870042139403075640) (lf 778319) (lf 778319)) (lf 3473755)) (node (node (lf 3825393673) (lf 1080950779504345118) (lf 3825393673) (lf 3825393673)) (node (lf 106115624272048) (lf 6789194527430081380360) (lf 106115624272048) (lf 106115624272048)) (lf 1630363545428901930) (lf 918821190502998046)) (node (node (lf 15637733513) (lf 7822239238048180518958) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747592) (lf 91268994875406) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905775538359) (lf 1116992774085738550))) (node (node (node (lf 1543626759) (lf 963857187447488528) (lf 1543626759) (lf 1543626759)) (node (lf 16174817457) (lf 8265060179407863906358) (lf 16174817457) (lf 16174817457)) (node (lf 14295916741) (lf 8560172045895129923620) (lf 14295916741) (lf 14295916741)) (lf 3359031)) (node (node (lf 44531361882121) (lf 6641602572536254922782) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 8855401037858544992332) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 127557308317776) (lf 1990887) (lf 1990887)) (lf 3408249)) (node (node (lf 86441664369572064459407374) (lf 7895990184446622285868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 135249057988616) (lf 117111747322053) (lf 117111747322053)) (lf 7584210991) (lf 819749701120606252)) (node (node (lf 3154485291) (lf 8855355985369596788782) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 8781587005880947834894) (lf 114912724082885) (lf 114912724082885)) (lf 16712130793) (lf 1008911876090257472))) (node (node (node (lf 1122313) (lf 1080959575597105168) (lf 1122313) (lf 1122313)) (node (lf 11363446580124630417428) (lf 7527172407557188288576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 8781587019075087368230) (lf 135804116066455) (lf 135804116066455)) (lf 3195205)) (node (node (lf 1220629) (lf 7084360459103108497438) (lf 1220629) (lf 1220629)) (node (lf 11584834534455200006170) (lf 8855446078252865290324) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7449927751) (lf 100066497314832)) (node (node (lf 1400995) (lf 7527136367765052981292) (lf 1400995) (lf 1400995)) (node (lf 127008023044231) (lf 90169349013516) (lf 127008023044231) (lf 127008023044231)) (lf 7584161873) (lf 1008901984982138926)) (node (node (lf 11068316686594672459788) (lf 7379517383576880857140) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100949364644900102929465358) (lf 107762072190996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3195139) (lf 1008916280780783688)))) (node (node (node (node (lf 1204359) (lf 123151745400899) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 1008905279020580916) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 9076626829067826954262) (lf 62127843385361) (lf 62127843385361)) (lf 3440927)) (node (node (lf 13758472325) (lf 1008911876090232848) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091751) (lf 8855392024062220468288) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888330) (lf 107764488110136) (lf 14899888330) (lf 14899888330)) (lf 3375445)) (node (node (lf 100615985488019) (lf 9150449838557864919070) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575599) (lf 15570108443) (lf 12953575599) (lf 12953575599)) (lf 13282196226605860028488) (lf 136352529055760)) (node (node (lf 12282290311) (lf 9150548925446248644652) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 82472901722126) (lf 110514274869385) (lf 110514274869385)) (lf 16712098005) (lf 1080962874132160564))) (node (node (node (lf 9463472261) (lf 1080987068958376032) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 8265006136212335362102) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309215443) (lf 91270471270436) (lf 16309215443) (lf 16309215443)) (lf 3506477)) (node (node (lf 783713206178758790) (lf 136347495546896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 8855401035659521736776) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 8560226106682844512324) (lf 15101321375) (lf 15101321375)) (lf 3408225)) (node (node (lf 153935386165268) (lf 8855392005370522796062) (lf 153935386165268) (lf 153935386165268)) (node (lf 680003) (lf 7674674271766769500168) (lf 680003) (lf 680003)) (lf 16040943819) (lf 1008893184392323102)) (node (node (lf 15637717129) (lf 7379562416274619760686) (lf 15637717129) (lf 15637717129)) (node (lf 15772262603) (lf 8781442890692871716878) (lf 15772262603) (lf 15772262603)) (lf 135805189939383) (lf 900827140743299136))) (node (node (node (lf 4764917767) (lf 783720896249823248) (lf 4764917767) (lf 4764917767)) (node (lf 7717953587) (lf 1008906378532208694) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 114360215797796) (lf 1761367) (lf 1761367)) (lf 3359035)) (node (node (lf 10035389073414974177288) (lf 8264916051025648255006) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 1925315) (lf 135255500439656) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 12819095695) (lf 7527082324569524437036) (lf 12819095695) (lf 12819095695)) (node (lf 954873085387358340) (lf 6493893502061884063756) (lf 954873085387358340) (lf 954873085387358340)) (lf 132507192090799) (lf 1008900880973979692)) (node (node (lf 11745452171) (lf 1080959575597367342) (lf 11745452171) (lf 11745452171)) (node (lf 13758980237) (lf 135249460641806) (lf 13758980237) (lf 13758980237)) (lf 974959) (lf 1080971125838446656))) (node (node (node (lf 109960357789828) (lf 963869282075574288) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416622741) (lf 8265042170506912530496) (lf 12416622741) (lf 12416622741)) (node (lf 1108003719927611542) (lf 7305739412282139934768) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227975)) (node (node (lf 117110136283283) (lf 8855247890182446678046) (lf 117110136283283) (lf 117110136283283)) (node (lf 12752142506) (lf 9150593984532266614870) (lf 12752142506) (lf 12752142506)) (lf 16040927463) (lf 109964249595920)) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 96766418878476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194345) (lf 1080971124630487086)) (node (node (lf 11879686285) (lf 9150404814656219037748) (lf 11879686285) (lf 11879686285)) (node (lf 44535523156041) (lf 127553281785876) (lf 44535523156041) (lf 44535523156041)) (lf 3449251) (lf 1117002669690388552)))) (node (node (node (node (lf 1335435) (lf 136350381572174) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 8855392017465150701620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 114359276273686) (lf 132505178579145) (lf 132505178579145)) (lf 3178789)) (node (node (lf 25840603766799) (lf 109956397858832) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 8855446067257749012544) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 9076689898154307928120) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 118209782210711) (lf 9150485867354883948574) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 7674476113383164837896) (lf 12819226783) (lf 12819226783)) (lf 136904835915977) (lf 810737553727979550)) (node (node (lf 127005338427527) (lf 7084360467899201519662) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 6493992582353198022670) (lf 128107132035269) (lf 128107132035269)) (lf 2039989) (lf 900819991971561526))) (node (node (node (lf 11074117765) (lf 1117024659922944112) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333678096) (lf 900819986267308086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 96768029491236) (lf 1744981) (lf 1744981)) (lf 3506479)) (node (node (lf 95668115988614) (lf 1117009263874179088) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543159) (lf 1008918473160114252) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348688) (lf 130855037943876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539297)) (node (node (lf 221203) (lf 9150548917749667250206) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (lf 1925293) (lf 1080953531370700830)) (node (node (lf 15637880969) (lf 7896071250339426730030) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 101164599672846) (lf 1679437) (lf 1679437)) (lf 9150697582724241866934) (lf 105564055650368))) (node (node (node (lf 11208302727) (lf 1008900880973791248) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 8855392018564662329398) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 7674638259462424887334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3350935)) (node (node (lf 1204243) (lf 7379481342685233922078) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 1008923970718318670) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1089999768120737954) (lf 3408255)) (node (node (lf 1843359) (lf 7084369473998944649260) (lf 1843359) (lf 1843359)) (node (lf 56630687899719) (lf 8559928838321111941132) (lf 56630687899719) (lf 56630687899719)) (lf 131957436268718) (lf 1116987276527599660)) (node (node (lf 26941055131685) (lf 9150539919346505515054) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 6125057704176870785044) (lf 13758931085) (lf 13758931085)) (lf 991297) (lf 918844286085726280))) (node (node (node (lf 13624254603) (lf 864791188308672528) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 7822338327135587500096) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 8781478938181588418608) (lf 761931) (lf 761931)) (lf 3457353)) (node (node (lf 954862087049461892) (lf 7527091324072197799966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 738667307118845964) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 5235040272)) (node (node (lf 11611185285) (lf 8855337969871575646252) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 107761535320076) (lf 57729259987013) (lf 57729259987013)) (lf 16175145169) (lf 900818892459933748)) (node (node (lf 26941189316623) (lf 7896071253637961613364) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 6789140491931134230550) (lf 62127843434569) (lf 62127843434569)) (lf 3244301) (lf 112155421147203))))))
set_option maxRecDepth 524288 in
private def p23028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x632364cc5106fa3132363c50906ed1b0627d83768d7b33ac6e246b389de363a358c0631a6d1abe0318d3a8d5b0ce46f044f380b213ca335c0591b65053609e814c82f7059c0bd434d86620d32334c2b90cd1053e09e814e829704f40a54149827a05220c5c16903150d961998364831b05a40c6436786660d9a32ac66b0ca91876335861c8d3f1af434f46898d7a1a22308c6bd0c2117ce35985f28cf31acc33c46878d921a1a33fc6c90cfd182636486088c931b4c324452f8db214ba32cc6d90cb117b636c85ec8d071b6434145898dba162232dc6dd0cb5193e36e864e8bfb1b5c2fe40098daa00222c4c6cb0b1114be363852e89971b04265448f8d62123a355c6ad091d1aa6357848e8cb71aa424746598d56123a177c65b05dd17b632c82ee801317b400445f38be600226f2c4f500b20f941b14db580a636d26cac0591b2904a619d81289ad301646b44d4b867a352a6a6c4b11a9935160328d4483b705bc0ed43bd867a0ef20c1c16b03050d6619c835886ef0cec1bb426382e2098a21ec33f08790d5619c835486a70ce41a94d0f80da343a6f1c05300b22e726f0c3db06a9377e17a82f3055d37760c880bc9b9310cc238418f89da05a46e4818e9bb7018403b4dd980c234b26ebc5011a5937560a3816499cb0c6c672465f84ca03fa316c65f0c59374e01c8d5c85230a4417b4dd180b601da6e7c00d017537366b185109b97162c2e14dc99ac6144a6e3cd870a211a6636c86989b3f17446cf4dc59aae125c074843c86970cc41a54dc382d2063a6d4c16909da36a26c7c1691b6a08146c74d5f82d2357a6e0c4ed1b2136fe0338d129b27364c34c4d9f8b16367a6dec1f505ed11b60368d1088cf11b42334dbb86f601da6dcc1510245195e36e865705dd366e27d8d9a9b2305a46c84db78b1616e26dac4ef07d20d8a6d9c27f1b290dd619d84fb073a0dd26d8c5b5056136be01c80769b5b16d423b4643815a180c33b46258c8618926d5c03700ed36a613f818e9b470ce40208da29b4f054405c4da5887211d2279c333050a13cc6ca8d8d9b1a19e26d1c3df06a9119e23384969b43056405c42a98b1e0bda151c2a305520bda6cfc45304ee168a6cec5310a91366e1ca852c9b33162c2dd4d9783b20bda6cac16909ea063a6c9c6d90d6e12fa6c8c1ff0319363e33c8d8d031907c60f882f69b1b1acc3154d8b83ee0f7c04d4d898a260d8c6c3c6750d85357e100818c88f30cec1cb8d5e88ef11dc24884789a4301b46904d85886611d21abc33906ad13ce279845906c90ace0aa8d7485630ac417882b29b0700dc2e04d5582ce3552366c6290c071b343014d81801e002c0904d7f8016048a6bec58b0ba216fa1b8c33b06e104a60338374824b04a400b81248c6b1b2431a4d7b839e082a6bcc5310ab90a5614d829505ed35de18d82ac9aeb03840914d71880e35c26b9c5cb17a535c60518551179d35be203841908222afa6b6c0e101fd01ee03d80b68b8301ec04d45bd8b7a133c2e041a182da141c0d043cd862e0f3232ec2ef0cd61972370c28b0dc2194e36986529ad701ec05c45c98b92323a0e9c16f03a6009a6b4c4f506c70ccc1b14d6784b20bda6b2c16d0a06137a6b1c55f0d85190e36a86428d2b19d434a4d43802e350a6b0c1d104391a6e369869a9abf00f41ab46d195ea230c2028ae08bef17dc368434986620d2233ac6d50ce905e60b381789abb017403b4d5b89ee14b26acc33109c20e241a44d578b1a125a6aac26909c600c40bd4d53881e03626a8c34f07c1353e09e830b0216052a6a6c13d061e029c0a645f18b32137a1e6c1d10486088a1e3c3c708fe0f3222fc45f0d4a185a002c58b09bd000600280010786023a2f7c0090be217ba6a5c5370779183e03f83d301350de6035837888df1b4c3074379867611bc28283788b9331ec2e48c929a93113c24b4d478a0e17526a2c081042a02da6a1c01d0171350612f82f69a7f09641574d3b82a234ec05b4d3d808a03fa69dc01d024534e621984969a6f0544090801d016d188636b86209a6b0e64699c4fb1a5934c607182f68c47010c13c80fe8beb17d43114d2f810602e21b9c33b06e534b619d83749a571404284821e9a430cec6904d19862e0cba309cd190c2534a61f68d278bf21862692c01d0241348e298855a9a4314241ba4d1f82da068268ec0e70241346e07081209a331b7435a4d1781f603d40134d158a0a344e19d83789a230cec28483789a1f05b428481a08bff1b342ff468d8dba1a32351c5410a8e2662337c6d70cdd1a4636e86a28bf317e43484d0d8d6e18c636c86309a1714a41d846a58bee1a92684c247065d341e16e852b0ba934160e8821e9a0713e42964d01899e13542ad4cff89fe16ea67ec2e1051533ee15a8cf985ea089a67bc16f02e20bda67ac6250daa19b242dc85b114a08dc4bf4cf380c602e2334c3010cd133c62fc860901b133be0be81fa99db09b433186478db2191a675c33d067e125a674c25504d9339e218845e99cb09640e882f690b708e411e885a8cd3095414545618c3e157e36a8624817f157c2668560817b02f400a80be8bf717ec33446418bf61902371c20b0dc618f6364863c99c701bc0e446398dba18e2670c05b0171337e3308cdd8dba184a30dc6bd0c351b6e36e86da99b7336c56b83f915d1336e201840d1585) (ReplayFast.packedGroup 6 0x16a42d58af8890b12141e44c2f8d36110a602c2550cad1906320869298030ef424b4bff808a0d525fec19104392fee035837297c7023404f822d029a354c5f0c6090c312f7e27281e2973f0e745cf4ba789ea06325d2cd670b45112e32d869708952e8e07182628d5317e43544b6f89aa168a5b6c65716d718bc0f5434b89ca0d2a5b3c2f71557163c1314047808e0d62503c07f1a9524660ed82f6913f039421e44e9808e0d5a134c4e90ad20f8c13446ad80c6369a1cfc39f0d5921360228ba28d5b010435646dd87921a1c35446d989e2357a36bc06b1a650d262728348825313ec09446d382a2018c6b54129873204a2368c39506a91b2e6e7807684d3371c1b141e3805a078c0bc4033806609a40bd46c9807601da361cd8706c90dd603083748cbf007407f434b806a0d2c0bd843f0cbd002627680088cf3140c68f46759866300a054c59509bd00065d28001035e00040d580a88ce307d4321c5350cd913160298db50406190a054c671015219e40298c5707ca0dec26286748ce319c462846c183b2137a33cc1a9000119de22983588ceb30fc33a8c5889c313ac2708d888ceb13ac61d46718002017c688466d80fa076a2ffc4ff0dad15ce25d84190da1131662c85cb188d0d9e25b84c284ff24ac0858a54831701746ba40af8a02344a055c0551b510006054837b00020e740de8c3718ae2e9461f80ab18a100060008c588157014436c4001974a315c054800106f602bc0c580a906f6315c61f80ab1b1902be1bd8397015e30da0c5cc3507ca1b72057c4ed187e3134004cd8d0ae6358a000cc59174a00040548c57186e06e40578c47009e0dec13f8009189902be0dc837b072e311c0278da9015718ac33c8de518a100065d28c03015202ac1d380ab000202a461b807300ea0dec62b8c5107ca189413e8127003a362a055c001037202a4039807506f60e5c6238c5718b230dc02884ed189a1384004827d0586049c289801d01c21b140558be30cde00cc6ac40ab877e00ae0fb809a801313842e5818e800302a462b800106f6314461b8b6f00a201e406283e51bca189433b827d0c0604940a380aa800302a40398c57072e313400080e1024e09f461b8b6f18b20144276818b19ea370a000c331186e2f8c5b78c5902d2014401580c500f2062c3368671001217fc00040a9974a315c05780a900be1b1c0d48c5107ca1b0461f40f781ee03b20c5c02f1a6d02a65d28367015e02a462b84c5037e062c1f286c90cea30bc360c0cb113d19d602986cb0d8230e20c5c1bf173e300461a8c3d188a013c065818a898b06f41b3cba5174202bc0548c5706ce13141f28c50898b131402781c3113e032c61e8c2f0d6618942798c4104fa310c27f8d7c898b30041f28bfc86cf2e8405780a918ae06e433a804f06ce0f945d38c53186a31142768da904fe157c36184c5018a101c6d98b6c898b2284440810d0562213427f831d055a056c12f84b70b72228c2e2840309890d9e0dc80af0152315c44f86d3155604440868a3f06ce0c74156815b04b212dc5038aad08322abc1278a7102860b145b3862518610d9e48c811102862d9c312836718612d9e622812d17c11b4e0628b6716da1b045b546758372315c6008c0517f62ffc1f28de50c4a19d436182c30ade13120c5c27f0315145601e835486cf04b45ef418b987a07fc2ba8325031502be62b8367015e2e921b3c05f0d8e06bc36940af98ae02bc5d081bf0da502be62b80a90a2a1b4c0de8c3f0196300c0278c4718a20f9461b84f50cd602bc3158679021a0d9a28ac515189700f46ed46c980a61b245fd4c3b8ae60d8c6c384c49867116462d4bfd97f6014460086c98d962ff2360c27f0c49145e27c85cf1b6d145636480610d8231341c48c58898b145c2628514974f0f9c1f28c549747114c1ab4ba180c20dca5cfc0610d812e761dc808696d30c6c67d460185ea0ad21e1c5f30c5502a602e8d5d001e049c13e8123028e0f0c360803718ae06f40d7860101520f945d240a997462db461e8c35019602a2300c3c3035e06f46ae805d001e049c13e8b690d8200e401b8c570c0218946258b9c8c032e8c5b680c50c012da602e83c30d82357401b803d001e315c0918127028e09f45cf805d037a06bc5b4840107ca2db461a8c3d015301e402881ff01512e7e5d1837d17412da65cf80cb018a2da25cfcd3b06fa30ec61984f5015d0f0e6ae8037007a00a4007805d18ae049c13e8c4f1b820f0c5d38ba316a62e842758d370cda19bc2af86c51b2a35a45ce857303522e7a1e1cdc118ae01746ae803d006e003c093827d189e0f0c1f286251897227c5b3c0cb018a2da40d48b66878700a46298b6d1896031403c83c31a6e19c42ff808e9b8301741b94d639ac635a2627c373189e314c1c48c4a9b6735a46d18c4a9b1f13ac1b14d8d80a237026b4c4e10a2102be02881ff031a1b3405746259ad208fe6c68d94831708fc312818a815302a4366818a9a772e8c5b68079186a30f40ff80510c0202b40708603024e18a413e818a9a6f0f0c6ac4c4f87060df462746dd9bc62e9461f8c370d9713d40ff86cb1ad1180661e8ba3186a2f845b6816903fe01440158079015a180430186290316063413e84c9024e037c2f746d99bca13d40ff86ca8daf34042dc46d589ee348a369cc5107063162365c67b0c5a)) (q (ReplayFast.packedGroup 6 0x3152780c06302413bfe25c815a9db33a6476c4efd82fa25dc77dc5df13353be62ef89e89b170c440518d8a9def2bec188854f04153b167778ec49deb01bc09a4ef38972047c0ad4ef18aa2398a777c24f065d3bb61958b729dd7141c2dd4ee9846a08b44cc4ee786223b9666e8e4e9dc70b2c41e417d82fa167c2a18e9882fb05f42a18a9f0b3e176c5504ee187923b7e24484469dbb10c422fc4ad08bd3b6e1858e229db333bc5504ed780b6017c10e4cef8bb62a7a0bec24d05ae0cbc0be82d7049a33ba6dec27704e636f40a24ed5885235c2769c359008e01040fd4ed1862e090c1974ecf89a2135c2ad4ecd94d2176c5354ecb8bb627a2764c9411d8f176c4a14ec58bb6279a5d9cbb30c2d39ae0508e6a9d8729ac2d38a629d7709641564bb388de04e25abccdd1d412c8e0858eba96372c8c5ab80cf176503165918b1b018a2cc2760c05d02413a367268e8c9d7f042c1618ebd97621ac46054ebb85862e5275cc00d016d3ade2aa8ae49d6b1a646da4eb380ba049a106c09f1c9e153c10686189d6336d434c860c9d5f003c0934ead833a087a677c2f105e609ec0a18cee96ef2ddc59980c11769144e1bd85129d57072c0e1805f034119e602f867883ab075426f85af03320aba629c11b18a53aa6327860a9d4f0a140994ea5812a07ea104c6390c9e08242eb82889d47042c1454ea18966353a74fc0a10962388a74ec51d038935f62a78d7c9d37235c72789509d33177c2f18afa9d2f155c0ca821e9d2b16942a585d89d23101c7484e9387fa2b92748ce431d1f02846784485882212742424e8d817a2ec2745ce251c1338241124e8999d60012743c18104f53a1666e8e429cbf397c06e4e83860a390a740c2f104f507560ea82f69c9f12cc727420d8c7a0832738ce7113cd026604c814499e333c430c4e7f861e0532734c0b51cd139f604f830f1c7539ee03d800b0b8139e61a78df09ccf399c26f81cf0ee536ce04c8db29cef240c52b84b1120639540a64e758962353a739c2cb057e29aa738c09f128139be118823d13cd39b617a86c09cd7101c06d4e698166009a733c7550eb2137a732c833106e137a71ccae51c72250272dce471cb60d62731cd4d061e35f2730c6871a662a3272fc089028939760c980b50441396e723800b007a344c1d743b7876e0ee40ed4e5983ae089a72bc04107611b0667b86c105ed395652b80a11205394e118823712a1394629285869c9f027c0a64e4d9c9a275405088e69c9b027c051892c99bf337c1934e4b80820d62724c01d024d391e1d883a700c2344a722c08103b5390e05084b10299390611e8237133103f607e81449a670ff46994e3f811a036271ec5611b8538ee256814c9c7302840a64e378cc20c9a71ac173038538ce18e82f69c63187470f4e2f822a12b40a54e2d8aae087a70ec4df0b5e067415745af8b5e16cc26f45578aae156426f4be3861e2f8a0efc2fd03bd09a61c1826880130e2400444e186fe1382702c2311c0937a61fc8de89bf712b46fd4db980c636e26c8c0511b212e9e02c8ba684eb09d470e4e2b87461452363c06d0d8d065e0cb805b038903ee07d81449c5306446bb4e278842130a712c2fb046e0c9a6f0cde106a5117e22f814a9c4705345f080da9c4312b4086814a97fb0c6c5fe4e1f876a1274247460788220362242c0d90c0a181c66e8683090a0532172c4bb02c90a3e01f81f903050a3614782e5051905262588d29029138760718aaa869719bc310834a8cef011433b4e1b821a044448344c58a62131270cc34f076137366e6818c869313941a446b380b21aca70bc03509ca05e270ac0651ad515de2bb86d4806713940194e13951e177c57446738bba2ba22fac5810a910d2601a83490ce617d40bc4e1189660532707ce0d112e177c4644e0d8bca382e2ee889a9c1318d43334e0391ca028c49543a1807a0e847014e0795aa177c541485790ae381442c822f11313816115823310c1215e42b886f047221926f6c0431bd91316280855a86cb01e406183e90989013602683649acb14c46b24e0387b20d52700c57d084d37fe29483aa9bfb0e5c1ca81c49bf704340a44df98b2a379a6fbc5250b620da42ac81950a1537d632986649be7046408e80269be310cc22a4def833207126f6c279030537ae0eb82229bd3126c6994de78a72137a6f2c59b09bd133e26785a29bc70ec41d484fb1a25146e28d8369074d3786426835703df025c0a241e983de0b8c0f44dc5849237126e3c5791b3937160c882209b8314cc1de4db58862111a6d9ca07092d089617d822b1b65088611282f3044136ce0e781ea9b5306441584da7893a1b726c6c0a71b1715541054d898d0e1862371c5550dc617620f3c17303cd1906105864107dd2dbe5b785489b0f16445d14d7d841618fe30d863e9ac7064410f4d5f830a070a6acc25505761a7e13686450c9a195c34f848b088d354e0e7822f03d534ee2fd868a9a2318c43238d1083bf0ba40ef826a9a6f149c0e54d33876a0f22688c1eb05d209b267dc089043e08940e68d8303da05cc0e24cf58906111a62bc5a5056131562f984ca8a7714ec26f43c18782110a629c1970559313e1458c478ca6185a622c25d086a03b2621c4b1014e053a620c43308e530f61da83ee987701ac68d4c379a4e0fba61ac4ff0b7130ce28283709863) (q (ReplayFast.packedGroup 6 0x1f343e8859505aa16bc63f84de8117057476c859d152a2fd4104815d153e1f342ce8a8d080e1534257831f03fa03cc5008a3704aa0c3454a897705fa39043e887cf0f963bec07886e104da2e1454c86450c9602a425c868d0c6a065429085b1161a0bdc0e682130cae07ac246813f02822c2404583c307d52c3655580e71b49084e0e682130cae2c5428583690855082676c8595153e27042a78977039e09440798a01146e09541868ed905fa39043e88efb01e209b45f286450c9619342e886390412195c31a861104162c346a980c11d4d2fd60ae8a9f0f9a16740798a8d0a9a2a543e88a0101e23cac5c2ca9f151a101c4bb8a830a9210a4046853117ea050c5c24f2b85aa02a47958c7f8a4217525f2cc7f17ca14c46b28ded0aba14840e14f598c2a18642f6863d04a606241034f5785aa16bc7784f55834607ea7a1cf4305ed3d4e16a82ae9ea303a424b4669857219a27a7c01f003202da7a6c083077902ee00e801701753d2e15d828a9e930d740388b42980b01bc03881c5058f14a450442c18612301215ec2bd14020b044f942bd857a0b0416342bd95420af451b4f4783f63a2c0e24f458482064418d8d048dc30c3467785ab02221b826e5cdcb0ba939ce73981c09e87136c01282628c0f08d43034f4195aa176c5694d7d846a35f2677c4ab19dd3cfe0b5816d03853cf62da85d49e7739bc11a8a9e9e5b3cb45134f3985a60cba79bc3b507fa0fba75bceb713ce15344ea4eb78a9e3ada160c2b9058228a279ac33307850b1e1638a6a9e67101c1f54f0f99ba3c3a798c5df14513cbe15c8a689def070c77b81c89e5b0b1454f4f2b8b6602a2794c7d10bc620da793c317048e3c9616e832e9e47176c2ce899a815314f40544f11862a3c42790c19905613c7e16283269e3b28042f18a269de70c747794f1b8b16133c2dd4f19944e3c5e2ed8a289e2b0c4418689b2878701641e18ba69e27091c18b8f1185a20cba787c6611c493bf65fe82f51c513bee15d82c5146d3be61808e249def00ec0c14ef18322377c6d4815117f9357e0b98d5e9ddf01bc06b4eed8c221932761c2bb059229aa757c2a1043908461088dde95cb02f405f8ae50aaa2f026fac5bf092a3542334c6691bea0c9a717c30b1c5d311e08a84ad0516311c0a54d19849634620f3c6490c2d060676185a90b562bda0becec91d5e026a079c17d03ce3bb40b280f30b3e3b62079c59b0b3e15040798eef0fa103ce124831f19ee379c2ab81950a3a03cc11081451b0617040c081c49ddf177c41e4eed85ae34240f34e93979a2e0c0608b469adf35bc7498ad29d930054005809a9a130c5c6844e1189660c4c0a5483986263842351c8390d4538e64a084b31c71396626884ff1cb2009a75fc09b028937ae0448dea9c8339044bb823b153d338610f822103ae33826f5c0ef028916fe1a78454833f141c2df40f980d20882079cebf01f203cc7348deb0442067c0134ebf82de05b410f4e158446385410f4e8b80b635aa6b4c195044133be2d585d896eb08546bb411b8142101c6788b1a822f046c08b802696370c2c721434b871235a41a586c4818b031458d80c101922dd20f3ceef1de2073c76483111dda079c15b817d04ee05140448e8b154233bc2a08c551d7d3bc67768ec91df93bbe0f38eed13820b6c77c4eed85ae079a771c03702893b2616d81e69d8b10e424b4e8781f23a1a739c52b00ed38fe30b846f026d20264028809004d36264738ea113652e966c48d32955b0ff42058aac83cf167c7628e991c7e1504762830703ce167c2d0817d18aa2e9477c8efb039e389433086630c7218c46c58225011a2afa5d2c5390b36167c7718e73063a2e9467b81db1bce020404281991de63aec0aa86bc9d8b167c0f38aa119de079c0be8c55138225dc0e785411d7f2a0c75eca8d1d370c440518555095e0ff41da864098a70c746294e3384b238ca729c2ef1c9d31567298c55138138fe0f381649317073c778473987fa38fa0f3c59f02ba1ce4764817d1d8a1ce4774859b0b3e16840ae898b039e3a6c67b81e704b22e94321853503b6051400a802109be066475d82af0b6e35d20f3c311039e3af404f8e4f1d9a185430c86170c6218f423786530bee081c0c282c30216073c2d485cd051604e428682e100de079c0e34ebd813e3bdc31f8e4e9d37027c18883151c9e186431e8ef71d9a0cac75f498b933220e62ed899a8e730574762859b0b3e16840be854113163bbc116831510721ce439e8943124a240c2d48de7011a0b0c7768e7b065632045d88cff18fe3204102850718b920e618a81cf045a0c4404f8e4f0c2a1864318863d040e0614195809f045a20e475f87a90f4a3a6c5274839907a20e456a8e9b9bce023428e8e3503d1262e18888d713363a6c30c86170c3618f432986e51d7a0c545d2832f039a08a46c5898a9d7b12cc04f8967021616a416185d9051a08041278ebc9d8b167c0ae88e713d23b1418a89b302163a842d482c30c2e11bc32985f702720a342e6806f030a143419581c89e1b08b40e78d7d8622027c6be8e4e85df186c17746e3895e1b8a099c61708de04ca785c6e50bb13c261a1844309120f12783c1c30396017c68f43b7876e0bda782c3131c853c0e0f58b6d0c6e123434483c898ab08c41168976890b027c2424189830a0aba0c3c189030e) (ReplayFast.packedGroup 6 0xa242f882e10ca100c651b8aa10b520af45008255061a1f3c3e589c10a82150c541897718aa0bf404681cf16da07ac243848b027e050431786330b121b6c32786490bb20a24135826d0aa600c40bb818683e703cc0458055140205d451b825503e60adc2ce85410a862a545418977093a03c417e808d04da398432543c38b5a16c429d41f38a4e1f343e880f303e609246fc8543032a3bda170ca95058f191c145c0f104d90a067648daa82eb022c02a80f302ea07cc0b2854312ee1504541808d0a721f343e88a8d07fa0a2c6e28281016614741de8de702b2355a145c5390f9a1f4450085590af217c454a80f117e6050c5c142818322092429c85410636161c6e2821f084a02cc17a86ad077a056415a8d57092e00142d1843508a2113c2828e691dc60eb20f9c9c10a82150c541897718aa073c75e4175811601543e687d10a4e0b546fc85b30ba9046e20580dc820b03c46da405581e6093c78881f302ba15042a1811b1a320adc02a88f5145227cc508895b062612cc75085a90216023430a86190c2e186c31886090ca61b94145828d0bb20ba417081850a9607b41108173013a301406b83f508160b1c2c34055849e3c440f9815d0a82150c08d8d19056e0c5c0798055062604140ba82719d4216a4106c6170ca6084a0bac10b04aa04f467b899b107a0bf475086150c2e17b432981cd050e0bdc0c2858f1c590416189813d056e33dc2a08543023614e44b387a9149e0bf42598e770c2a186430b86310c8e1a0c34c86090bf211bc10681050bda09b40e680f1043e29740ca85f0820b023417e82e903da05cc13381750a520412106c54b1caa3cdc52b4175841a04ea082c7a90b0e0fd40828a5d0be2065411081c5013a3bba082c49d1dc1015667b85390e7a240c4a18055039a0bdc2c78e9709bd01562a188d705fa1504492808d04aa0c3402a86830bda1204699892c80ab235c17e85a904aa0c3439d873703fa1b7c32886cf05160a2402a8105030a09c432b8487028217642a584f10442063431385ef005205d40c185c115fd09c646b82fd0e7a33dc317864504da03bc0788145126a17342cc850d0aae33ea08dc0f31e2a046c47a89a3145227cc508895b1c9e0b0c2d4810b011a073c11686150c2e18c43298cfd03d5046e138811b05010b8e13786148237095409e8f150236185430b8653042616a44cd826f13d10a0678a89671366293c0e7822d05fa02347728b6a84e3239c49288d7039e08b474d892c84df073c17e85ec83e7093c78880f31e4e0b74293854303e6149c14781f48427095415d8ea2841b01c452242098aaa3cda0faceab0ba907ce0a285d51bda3aaa08dcf151c9e3622045c08b023605920f0c2d51c51046e079811b049a151c29f8f1103c207cc126831703a233dc7a182f70b1e09d426f8145032a0a3c682821d09ee3d1a0f9c0f31e323b0c76682551e2a03cc1098ecb1d8e3d0404f8d7d1c9e0b8c30a86190c8e18241368deb0c0d078608d824d1e2214fc2a380f31e4e0b742ce85951e2a078478a82dd01e607cc3c9878f11ea268c4f98a1109be12cc11a809f041a1044290818519c63b6a0f9c2dd1e2a0f0c0f984b3041208d42a78d7d1c9e08340fa82e30c2a186c0c286470dca176414087a90f4a297426f80f10a4238d413842098ede1dcc4e689db1b12082426f8411093a18542d886830d32341c78489c683eb0b7474641f391ce240c11a82bb1d190786513894114d23a847328aef04aa0aec08586150c2e148407886470ca609bc6af8286823707cc35881f5062e091c19782b701e6084c78b80f30426078408d8ec683c3152429881d91b2e088c13a8aab028a003c2e0411b81e6084c08d823b0d45046e7668255062604f40858ea10c2a185c3238653051616a44cd8ae705fa046c2f681e104d5084e513894114d22bec7508255062616a40858c4e83eb1ac40f98f1503ea084c1e18ecb1d8e25444f046b183e603cc18a82d11e22091c57286b113ce3b2a572c5a309aa097c58449e79d8e25466be81cf1e451ac607989e71ce2289c57d82c915c907ce793859d0b2a07cc78a82dd01e607d410983c312a2153c4f086b111ae24d448182fd039e03c415d826d0c8a195c5838b0f04ea14c4584c64305ed25464d9895113b6362417e80f105762a7e30a864704d91ac60fa821307863c5416e8ee90a9e278439e832b0d6127866be8e4f05c6073c30a898f12ce191c07882bb04d91ac649a890301e20aec5f246438c86076c32fc145091b003432f43c385d209544818d7d136507d60798a2714d209540fa41f3862a0b7479381f30a9214c475b8e4d017a10a46b78bce842703cc4ad88f51e1a268a104c8e713b627844e683131c4212740788eb50c2907d6079899913ce39c4513894105fa073c1888839027a0bba0f9ccf70b2a14f40f984d10e7a1dcc41b8e671af907ce67b85af18fe02a2045c0f302ba022c1048ed90a7e05743e687d10b2a137c29081f3063e07441208195043a087c17b82751556051407581591b6507ce54f89c10a9e3cec3e8853f0f9a165426f8a01146e09542a38a8308223bec3708a990b6207cc0fa83690a0210ac64641f588ee054c08c811d0d622aac17b81d303ea051433b8039018a0eb421641f39382151c54f81f703e6051413a82f702ae02fc76a8a8c841305740458ed90a7e)))) (q (q (ReplayFast.packedGroup 6 0x26c0a280ff0b3a20f4164870b003620243ac808d0f6e0c1c11b8e2517d32dec331483197d62fa41f28b8c904f2d740868e3e903b073c0538e628c67042c31947b781de1e4c07887b7104d1f9e258813d086238c45ae47d7802600843e1c5410a86026a3dbc339067e1152220c44107890b3612c82cd062a0ab219ec7b71afa364c1c3833b067a0ce43e183e10a8e02240af87d7103a0ea43f386f70e5a1d4c189823b1d21207601087d70036057c05c84d709a2156c6c48387037a06bc110881d0fce1bdc6b8876a903b362429587d7103a176c38b481d82c6134426b855b0fae37342038cb88faf0cf419f8021092e12d400d815f0172362440e87110e86028441883870fea134426d852b0b72210c2d38bd68f87135c268855b070e130c25b85610f861fd43f387e30dee1cb42a683fb1b411f0e2618561096a135c268855b1b120cec19c83a902c6152429581bd036e077400087d7190a1f0c2ef8822990b0e1c642834907f632e62a68cd08faf1f5c2ef8842990b0ce42a68c850aea32e2623c1bf036e311c0fd4da181422f3a6c4c33906761edc6c983a68f6f0e1c6c481630f6d36261c385e30fea0e1c01280130042177c3fd85430b3e167407f85411d7d0a5e14b8c889ac312d42394175861605d26aac3171ac12c3625a84c28ac3006c0108da0885715846aa4387870e0dec6c4438786720cec58683871b6615fc2154e2d8bc217943eb46d98c4e1b62586c42b1b6615fc19d8339161910ae716837b085636ca71ac0310e1500ae1ee802a9c5b364c6d94dcd903a178c3e14d93867a0cfc6c94db386760ce46d98b3f16860df45a34db386760ce46d98385071632c26d9c33b067232d41c08cc29b4b093c7924d938982125a6c4c01b002601da6bec33b0672108c29483a68f271c2c07987929ae700dc72b4297992611646074291852e0a426b7c5310a6a088a6afc4cd0a91144627185109aa70f7c693c6770289347601e83569a230e5c5d04cfd915e101456143e98aaa153c55740c182d23cd2056cd431b71012e02580c107d202b267dc9b50b4e26c2274c2bf1545011e274841d008d33be2768dcc99c712cc1888d4d0aaa186c7854c9b85ea3aba4c5c0a71315318e0858d4f057638fa627c5610cd502b603c820501592a9e0978c1e913b12d46204409913a229420488ac913b10542078aa68827104c20c889c988f0bcc1974c05893212846c98db497eb13ec1b84be5814e30da5d7c5a708c52ab62078aac970b179474c4b7b85fa34425bbc387153e278659f8389169507fe0ff8baf17aa08045da41ff83fe27846304b6b80fa0bda5aec3051c412ca604f8e7e963f031406380c301962c7a58cc32105ed034606980d116312c765bb8b1d165203345ae43df87be392a590c387161b2cfc5868b4a963b030c0638b20962b0074007809a81ef10d407b4b0f871a32d21c3c387197a0e046644b0d86fe2d0a1c3c387071a32c2584c49b093229fa583c23112952bfe28e8d1e95f716a42d58a9c95df2c7459780d1166d2b960b58ae484b708dc118874a81ef096c07b4ae582da070254fccc3199e0e1c5a348cd8c26052a101c8cd0405279e11689be8407234446e822d109507fe10181ff18e527861028c90919b27844668231108927861158237108d27366078b3302562f9a4a8c2c310fd25065df8b3901822dea41bc0151c91194626d85a28427084c12a826f0ca120ce0868e3f1c411f2e12a826e8ee704345d9420d86160832367cd73177d1ac616882d704c51ab602d8eb900ed1a8e16a81911bbe2ff2319c2bb172905fe0bf8ea4854b0a943194669860219a2321c00d001602e2319c0e70b22098a303c2550b1f0c2c6234209895e028c10440fb812a03ea2c4c0691a39113e1868cee85c3027c711426b8622393a0f9cd271e6d061e18684b302eb042c099c1330295022e18a8f38806300c474c808a80ab0be41364031806203cc0ba818702ea015401885e303e6167419180f3144e29a457782f904d63904170894104aa3a840788a9e85c3165429f8e65032a07445138a6904aa0c7c17b821d1a0a2aac2a584c509fe1b8407380eb15ea056423d426b81e6289c12a82f90b3a2bbc183826a83e716742f18241060e03cc5138a6915de266417c825503e638920c7c04303f505d6018832302ea063a15ec2f905f6256a0f0c25d03c1063e01885e30b2a015418d8cf70b3a064416a827d0b8a00c41918aef057a0b84720854703a23d1429f8ad31da6131473284291ade326c2908c63192a016465183450686063a170c0f3144e0be441b8307064e198466e8e3903220b547788f570b6a145c29f8ef6857b03cc51382f9060e08a4193866301e60c6c67b82410b3a26641148aef106e289c79580f115a602346884055806203cc02a82bd030f178c0c342bd8b3a015401885e305790b1e0fb8250857b39bc18380f3144e29a457782f904aa09ae19381f3858e198a0eac9a3057226ca0c3cf2f144d01560188055064605d607985e31e59015673780f30b2a167416a830706463c7479485e302ca0be44198aef063a0c9c07886630c8e09b412982f703aa14d4321403181e6022c02a817503e600c40798a010a8625dc17e8541150614e41248a37154216a415e830d0f9a1f4416f81871dee14a428e857f155a0014652418784aa1f343e88185032a) (q (ReplayFast.packedGroup 6 0x19847428a589647101452c48cd8b3a29b241ec3131112390c52c469b9b6a1a6c71047e38b4a16c43f147fb86860f123fac32305be27d416287f502be241425987fb107a0404411483d896a130c44485d30ba216542ce847508ee10e4131883d028a03fc3118039038a343c28486c1042e2c7241ec8890b3a297c3fa814307ba20f452384d7108701c459547fb920a299408687fa907b294424e883d0986127c25b84b514b2241453283b5027a10c432c86151e0a222241eca5114b20ed444483f5093a10fc3d5816302be354c51c8905060a12c40508e430c2a186434186990bf234cc1f68f37011202341ad854b028a25a40778db514ca177c53687d10a3e16c41d6850b03561752411c305101338fc0a547f58b3e1fd44fa47fb89660c4c0a5861708de167c4fa82c5026e1fd6078859d14bd1ab63568b968fdf0d0c5f747e38fae29923eecbe51a991f5e0868edc8d371a6c30b469580621c1a20dc38308361a546c747d18b2a14fc26f47b789fe14c400247b180ce0dca3d6c5310a02137a3d4c5270b0d1e861a8809707c1052605083b507fa05223cdc4b51b911e6625388cd097d045e299807f0779004e00981168787004c1e140a9802602a23c9c0131cd11b0600986c08f03004c73647798026359229dc0130a751dde0098e1c8aaf004c2ab45af802616ba3b5c0131be51d860098df88ebb004c6f34759802637923a4c0131a2d074e00981d28be3004c2f840058026001226fc01309bd009e00980268da334d400586d087cf0f9c5ea83e519950f9e1f183e7178d1c4603b85618072051226bc0611b551346102805119dd0f561378662870f0e1c2aa854d13c50e1e4e9854f15c10cf627c85b885c7051422a804107aa0d520bac00f1afd00862ee85e5150d004e19e817500261c4471685410e91006e2da855080270cf4009815d09a2006c01080b9079a0b8a19cc31704863412012c24f1e21004e19e856106720e1c26b8025002615241ee814501fe0b8c13b8d088ea70c4c71043398b3a0ce419e85608e17093c16e8d36882704f41898e52870f0e1c2a0841306730cf4171824719d60cf40ba833905c5104e19e841286733c4419c4387867a05d426b85490e161d4c1c385dd0a4e1fea385c4d70e1615223a9c75309ae1522385c24f0e151d4e12785290e17161c268c4d1067a05d2268c4d10e161d4c7674749804a004c01087488ea7009400980210e221d262cf85430b3a03fc75f44d189ae13442b18ecf1e4e12ec2b087108e87167c39ec59d0e5b03fc0a2471799be2d72388c5e50bba1f72385c5411d9d1bde25184be89e7334c6618c6d09e6307a328c2431aa9184e0988bda8aa30b546d444139e4e0b8a204c409081a104a26dcde9085b12fc34386ba869314a403b433f81e2318a197c613097d0b6616c832e8673057418b802509b6091c19782d70d620bdc0e683390e861eb4421879906770c2c1384339893e179c3b087490f621e6c177c13d0616353c12a82fd05dd0b8e2b08175067e151c0ae82e306720cec1a485e70ef10d2601084d70a8e076c012801309b60d2219dc33f0a8e0b8c01084d703b6009400984db06760d262cf818304c60bdc16e832b0ca10cee2b0833f0a8e05d40ae82e306720cec2f387608677158419f854702ea057417183390692158419f854702ea05741718339045e262c37b43398036008405b84d703b633ac24f80250e861eb438887770eba04f4185809f029a185419c859f085a0484591884286731eb43e5879885c700842b08175067e057426b854703b633ac01280131e220c54168822905ee094c12c82e30b3a03fc0a2808906721d0c3bb875d0f3204f418781cf05fa2db219cc5e102e90b8e01084d703b60bdc12c8253045209f424f801b00260b8c19c806f00ee06a41bd833b0e1601bc24f84190bce1de43a482e1861e0b8219dc01b004202dc19d87430e221ddc3cc8843061e027c1648e23175a2eec20286248673004c01084d703b60bdc12c8183093e071c15183390aa21d0c388875d0f3204f4187809f039e0bf47ac814c8e17179c38b45518bce1d843a4898b10450b8e17183398ef2179c3bb42e38026060c24f83390e861c443ae8799027a0c3c04f82e302990ce600d8021016e0ce41a4c5e70e910ce6268852d06f60efc19c86f70aa2029c4c58d7917520d245e246f78bce208a216c27306520bda19fc56109ae009426d8549049a10b40a2867103f21bdc19f808b04c60bdc19486518036134468f80131ce63c1a19fc339067e115432846f7828a07e437b83291b791bde740832e885b158426b8549049a0cec19c8143085a1bdc2148c47074d0d966148c0f18362e5c1b28b648def0cec19c8429075110b62b084d70a92093400d802102ba02dc009842d00ee0e1c37b876b0fea08d40624561849e150c3eb81451bda05742a084d10ac2346419783150e1614a4783470b99d6127c0ba83870dee1d4c3f1872d17c61daa2b0c5430fae05140ae854119d60ca4788838704ee03bc24f84d706760ce4010827505ee076c3858529074e0eb46e3856103560882385c7a10f02318c39641758f26099471a87b7067600940098339004233ac24f85410a86026c0a280ff0b3a20f41c382c90fde1c2c3e8815d049e14a4788873d075a1ea403781748e171e4c0098265004a38d42a080210a86) (ReplayFast.packedGroup 6 0x1e0c2a0857b0b02160c3a881450f72057c33b808d04921c940b68011004605ac3b38f4f013e2d845a98b5f16aa2d645ad84f106950a160b183a482df058c0b78783074905be0b0816f02d607ec14243a582c20e943ec471f811a0892377c1610ddd1c7618d82b48e3315e42c1822082c3167c0b046f782de05ac0fd82128ddf177c2f1883e84f72ea404f8cf082e305c40b5827a8ddb0b2c15f87ae81a30b3c06846eb894e353a312c22b064d0d961ce836504261bc437582db0c491bae1ce82130de2189437881610dcf179438346258bbe1c4a2aec2f905f61d321cec3650426082c16d816102ca0e743a882db0efa0044011859d19ee1f1407f831f01e21d9c1168be6873b0d9410582db02c2004400f839d028a026c2a085e500610e761b2820b05b6050c138420b850a0e74105855d0ebe08dc312815f0bca03ca312c7af0032008c09087450216303a2aec5df050913761d481bf074d0a161b2820b04261e742ae87cd050a13740af872489bb03bc15b810b026e2d5c3054285842615743e6815f04261e743ec84d30032008c26e81210e4a051408585bb0b52304c3c182848abb17743ec439d84160d9410982de84170d941ce82130ea2006400f8cf705fe0c7414d831b0e4a02dc3b3809f04d608b40e78bb90c3218f42eb820a873b177c1ce43e7880a1bda1cec365056e1d7c1ce8745060a38943308745060a3374721881e873b0c7467b43658e663cfc1098365073a1f643d98529074b176c3e9439d86ca1ccc5728f3f042605b41f382bf05961fdc294839d074a1c4c41f82850dce15743128c5e8dcf321c312c407103d157631284f3880e322a1f3cae51e7e084c008801900ee14a41428c7a86cb2b9400880191b750a16142875b0dd608e438642858de21f4c11d875084e30044011873c84271db410982d715ca084c3c6816b19ee05c413d84dd062a134c2dd8271062e0c6426c816d00220064011801f0242058c0a180b700ee0dec294839d074a157434a84f306ca17741f3810b126109c61098cf7062e0c543a7876505ae1e34138822d0ddd09c6572801100320d243b284d909a615743d5854f1921084e67b831904260c5c38e87190e3e0c540118019024209c411686e684e30c6418a8723057605b41948c5d09a63cfc60582851902173c6cc421399ee0c5c10987630e95084e3b6802319ee0c5400c831902420c5c00f80b705fe134c26e85bb04261d3c3d7877b0dde08b404f82c906522ec2109c16d0426027c376822d04e21d32376cbab17720a145c94213827a1c4c37686eb0b52084a3b1c315062e1d943b1813d06320064011812102161e7c30a8e108f3f0c5418b87650576095417e82ff0c8e17b40ef8329181509c6138875e8f1b0b5c79f478b863233da3adc237047a1d6a3bac70d013e1dd22c7c5ab0b1d1db616e873382da004400c816b1ce63cfa380c4231ca11be62df81431aa11bd62d58be4890b0b546d8416199ee0bfc2ce81610022006401180ff02be058c0a2808907be1e0c38084850e4a1bc43e980f10dea08d43b3831b02421e740858c4717b2174c2b88bdc8deb1bc40448e910f7d121624285e30e7d12160448019003e121426184b501721bd42f188188deb00642698d13058a03c417f80111062174c72380770e662ddc2a386f50fe2216c7484485858a03c417c808905fe136400f83f509820f741de8497085e1be43b68055090a202c3fe823d1d211db6322864719ba198c7218327047a2062242c49d05fe095437e87a310320c6c11e84850ed91bf609e878a8df304f437c86fd093a1e2e1da84b10db91cce0788011003201dc39986f90fde1bd2399c2c501e20be417f8733064e08f442187f08e670b1407882ff0cc61994323846f00aa09545f5879f0fe21f7c18d823d090a1da2380c7330e021f14414823d1d2220423c1c011003e1f0a3bfc41d098519d67878e4287a319d462841618b3a058425a84c30022008c00f81630efa03fc0a283dd190a026a0b0c59d0f160f4415b816d0032008c3c681610e3e33dc0b182ff0246311c3eb8c570ef50f461e8859d0f150f460af871f0efe1e341e8831319721f5c2d582d50ef50f460af871f0efe1e342568023027a004426e83f5098216743c580ff087a10c424b83b3028a0f440448da70f051dfe00880230efe1e1e2ce80fe8eff12d4261815f0e3e004400f8cf702c6051417f877d01120f74376809b0a861e5411e8e910f0d05863c3878d096e05843be86ed0986134c00880191a2631b43bf80771e9131b62118c6c99731e3400c8023098612dc38f8123021a3052642c54318db178c3ca4c4785760afc3be4c3d89a605b426e85b905612fae038813a97cb09547a54b2787f630f258fc4fb1b7d03460c88d3e818b031458f80d1164e03345ad4bdb919216a44434bc584461de410e4b2381e6228a534c4df0f5a13dc1d34a5f895210041ae83f094b314840e347f59c86101474747e38fc629a441e85e514711f8e3f189f50b3e29b441e85df14711f8e41e8a3902be241418288890f56099417c82c51646297c52c85df064e3894536822912d21fd43e887e318fd2eee24e8f08964720f451c859d0bbe29b241ec83d02c629a2466cb7b0c2920f60ae8905094e22244668a5f093220f466e86b5164612fa466c5dd11992eb621c811908e92ea62538b2894b3))) (q (ReplayFast.packedGroup 6 0x196a1b3c3eb06ce0cdc19981630f9212ac0af872706261c8a1f5c36707d6058c3da868f0f7619f420586f28cfb058c1b386f302c60d9c0af87270cfa1f02347c36702c612d43478e270fa91a3e0b183670de61f0437786930c3a3c14347432d838e0cb40e2467d862619f2232c4b51b090d9e0af870f06ce119437d86e91c4e12d437b870488cb0d9c1f5833706660cd435187e10e561f9471383050966390c05084b50c32185c3f585f90d4a04341f985d708c91a8e1b383eb00e21c6c20086a30e5e1084386471b86ce1ffc3988e27096a1bdc40a470d86620ccc386470f8bc61c3c1f587f30e36100440d471b8e1e0c1c40d867d02be1d02386cb471986312c65a46f186e6002c1aa439180d634b21b3c6f106ce0e441f585df0b3a1fe43a388210e520fdc38646f182be0fd41c886f10e1a16742ef87148e1b0c1c33e859d0bbe2082378c59d0bbe1d1a0a6c0a107fa0532351c3050cf90e460af830707221cd41f587e90e06102c409867d814205321c8c49d07d60cc419b8333066a1a8c3958731095e0fdc374839100e219f432d8b111626312c57e46a3893a04f41988337066a110c351869687230cc4199807107211a8e259865a87d7057c1f541578222055a1f5c6f108460fac3a085e30d451bc635183eb06621c341b386e90e5e0c1c39883fd0bc61d042a1871b05f608dc04683c70bbe1a2c37885fb0b3e0c9c16287208e1b1a8c1f584c3096e178c2a087408e0f06ec0dc83b08dff124424986f88de3057c3a346ef895e0ccc19a854d1e651a8e0b183eb0d1f057c393414d86660cd42588d2902990fae1f584b306660cd434783f5083a1ffc38686fa8d1f0fac26184b50d1e1bbc401468f8d1e130c25a86ef102a1504259831306660cd40508e430c32185c2fc86a507da101c373882e8d1f0fac37d81630de6178c2a0870e87d70fac26184b50e490fae38385db0aca1bc42598331066a0fd437f871507d61a8c347849d0d060f12392c6f10e491c1e37887070e53130c25a872589660c4c19b83330e0a1c8e0868e210c2e1a9422e470788461c3a378c6f10846130c25a870701422054377c4b30ddd1c1e25988390c32185c2fc86a50e0e1b9c40a470786660cd41fe83ec8de30efc2598333066a1bc439287070e451c960508723903612cc09e8331066e0cd42ed88210b3e16743c4881301e21274225471389661762386c0a10e0f0fb4349861d10711bde2568b5d0c2e1a9437346f18de21bdc40684070df51bde1fe83fb0e1d1bc63ff881b08221bfa1f5c333066a0fac1f680a10a9a1c3a377c6e70d4e18743a946ed985e1aaa373c3370666043422e46a38b3a1c0a108c19105aa0c6c3518211044d1126224847d08991b8e37180a3013e24ba371c9d7014223a20c7c143031e03fa07bc0fd04b20b3c7438e3300fa1b8c00980f68dc709641678e8718a6009a366c53d02c11aee292841f07611a5615d82bf140919a61208bfc8c670f641a94623839e08b474d45f5964628222f8cccb08b230a22f5c2f119f107862998160802300440f045af80221eb22aec01114d1155e00887b68a7700443e840138022004a1e1c011078502a600880a882df00440b744df80221e4a26cc0111d11135e008853a82db00440b644d38022155a1ebc0110b5d0f56008876a874b00443b0439d80221d721cdc0110eb10d960088748869700442f84005802200120b0c01109bd009e0088026803f155440e4011803e05841a5876d00221c1c2f286f086970d2c00fc16106ca00442a18163003d0dde25a8d12803f007c378434b80221c1c2ee871285ff12d47134161802205843898cf70656177c3784161802233dc19586f102c21b9a00fc70d0022007a179c5310b0d078605a80b3004e004c0f0403b8a4e09240e4803b03850a9e15382a105ed07c60f8809a850b114c3114205801e002c093404b840a012c3668ba685072fb40958b3884bf0c6c17a825f178909c62558bae84b70e6c26b422f85e2326a109c22f131505f625c8bac82e30bcc3c0411787ae045a0b7c5071cb105b618d877682d720dc0be415785f219a205bc3110dc5008e21a8454803f17ac2f4870702c21c4a00cc2b904aa0152008ccf7002205bc00f878b06520cac18b83150a861bdc05b8031028605c42f080230032048441e873f04b618cc3ca401f802205bc2a1816c8023004400f816b19ee055c04d816f0a8205b6141803082af0cac10940b78032007c0ab80b682d705ac0b7816d0a821a520b6c16d02d61504141416d82da1bda12dc7750e7d05ae1ce816b02db0cac67b416b82d605bc0b2416b84b60e7426c816d02d633dc0a2831d0bea071c13b827105bd0a0e2f285e10fa5096e1ce816f02da01bc0dc825b050a03cc3aa878f011a33dc17f832b0f9a0594162831d02a60c7c5b18b71160238943d2876f05060f52142c2290936103c14280dd0c121aec25284be850b023467b832b0bca1d4212dc39d09b215240b78805049e17943dc420b894e2f8a0b7c16119ee0bfc0b782850a861e0c2a0814502be0d2c18d820b0cee16042c1825b0372130c00c84b5056630f212dc25b09a605b400c816b038e0adc13b84c30762157425a8377064e2ddc33087691dce1ca21a5c2850a86057c0b78cf702c20bfc37685df0f5e1d143af8f0f1d410a16377816f82de058c14285650a86) (q (ReplayFast.packedGroup 6 0xf1634e8127078a1544345893d15c20c142658cdd0cc21ba457c82cb1c4a151c4ca46e98b3e151c511809713291a8e20e834f07511a762f1855195360f142fd81270dd22a6c2ce815f0a8e2a4c48886a309660c4c545840701423a44721854d0112185430c81450d3217e407783ef08fe3b7a1e2c705078a1c3c2ef8af8878b1c142fd81270e1e2b842cf8a2305f22b3c1fe83b50b3a057c5768d53127a12741828e430962028430a861919ba191c34185f90cc234cc1e283ed011202341a1835b028a265455b80ef0a76006428f82c514ca0eb419385b30316154434e470f8bc61c12386cb69033a1b02384ccdd05f20b1471b4705824e2a6c540868b12222a2c0f9c0a109623c142a681f28dd3176c54e468b82be17ee37485410e0a2a643748127159a2b7c38480f31442150c4c9808d046e0c1c17c859d15d61274699868b0bf63c7a384c5df15ed1c1637485410dd2179454081270a8625d4046840f094a177454e859d0b3e27fc549849b01e212fc35b86830d323b82381c49909362b1204ac095004d1bee13186f7962a0512379c40715bd1bbe0788446886b167c3c34351886a0d4209bc0f1026d1bb629f81608dd31b9c54c85e315e91b9e2f285e115351aae57d8a348d4f0c6c6b146a38d4e1a8a225c44b0d551aee6188a64833f0a8c2c8819e8d57253c11889748d4f08dc11d8a9a8d4725d411e89948d3b1a744df823d13c51a7611882351535000e2f980028b5b16b4701469793ca265c49f820b15a11a4e4f285a919f51a3e56885a914991a1e1fe80a109911a1634288d489972b84721893c8007000c26545f3800617ca2f7c0030bdd1a1678289888d033a847828a548cfb2ca46a789b08ceb023432dc1cf045a07aa08dc071023517f653a84231bfd16b604f80a113a5143e41c80d797c2035a264ccf11071131e0778186895b0e9c2828e4689430d3c35d4479880a103c55e445b8bc22652225c23713cd11262f0893c8887042c3cc442d91aa08b447242b992ca08b44d84127824e0ae42a188c30bc6058c44a42b9824e217421688950bbe23142cf88770bc6230c183815f0b3a0e942a0884f0a7222e428c88ab027a110c43585590892221415c82550896092422d83b51161116e24e81270b0e1c041fa87fb1141112e17d86810d0a1a2c32b86490bf6077c19344498bc6230c2ac85df118a146409383d7033a142c22285e30492230a222c2210e021ec2221c22b003e22c2216c163024d0c6618c8da4824f23042f28895024e23042f088c30bba23142cf88770bca22542ce88b9094a03c4631814d11090fae25283f9041b0ed46a680a70aaa30da073c20d1a9d01a615080e700d1049e0ae884e80d301a4093436789a6088a1a8c0f50b7d0cde1a88de2866b16c42d681608667075c009433189b214cc24b4097858a0c1433a409389720f540ad40078126025c013400380060ccc0ae800708b6129419883370932110c34c86b7097e0fac20786aa800f177419a83670a8204f425285e1108220ac2cf800701e21e5a1b3c5410b3a17742f08840866b0cd409e84a506ce177440743678b3a167c400878501e2001a19ac13d094a0cc419b83350936196c2ee86970d6a12fc20784430e06167438a4333800617940018331066e0cd419987bb093617743ed859d0f8e110c34e8687078a103c3794333800615042f087d4811f045c24b400380060d9c047882c829b0c546d2408f829a0d9c047842d0f9d05361b3808f0f9e111439d84b3027a0cc419b8335104a178c41a854106661bb2047c367088a1cec0a68825011e11220a6c3670896111439d8df106ce1c240a28313029a0d9c3848e7907b61fb4038870d0802205a225c3670e120d9c07784450e761124412831308960536403814d102d112e1b3859d0a8220ec2ed883488930cc422484b306ce1a5c66e8d4f0f4e1c241358f130ee11116222836708961c241b383310062150c2a086770eae201c0468b7e8897050c222c36706621114412868f0f2203c40a283df17dd11161b386a3085b16741b385df10750cce1b38333104a127440343338932126c400400786620cdc19a84990895000e0018007066610b408684788667001c0018333088a11e60ae845b8e6a16742ee8746888b000c003842d8bca1f1c2ce85dd0fb50fae39785410dd210643a0433386660cdc250845d0d4e1874708400780060d9c4128367000e167441d400789560d9c19b83330b4e177c22d87cf0d4e057430e87530e75000e1b384ad00061cec003843f1aa60d9c198815d0d1e1f3c3848791060e0b1407883eb0cc61a6422443eb86ce38942a38756800f0d9c00180070cfa0d9c198833707d61a5c222808f81e21a4a003c3311621000e19886f7162210b437b84ad087e0ccc0018b1308f22bf42f285e1000e01c437340078fe615043f04003885a1bdc377843f0992131c199837b0df6001c1ca8b170bc2177428786c50bfa000c1ef8b02800f0ccc5894003800e000c067808e8df72c4c1cb8afc8def1264198833707d61a5c22146ef893212ac1988337097e1adc34c84428dcf1aac379442d893212ac19883350dce10b41e246e7881e12b435585e50de51aae0ae86e88d4705743e746938f221a3e1b380f30e1112b61b38337066a04f425686e70d4a1aac24c867d893a201c2a080310e110fae19b83350956) (ReplayFast.packedGroup 6 0x1b240e442438a861a0412185430671183643880a7116d140e2ee85e111950f361b4851f07990ce6340833902ba151c281456d8c1a11bc34c86b919ea12fa281c50b0a06178445a83eb1159142e2f088528a07178443743cd8b62142a19cc5430ada1a04121c3cd04860c5c7888ed105ae074439d8d4306720bda1e6c3cd0ca2140c691456d8a8e15b23a2c5e113d51d06574855513d51cfe2f089448adb150c2b6473d86261e6239dc15d0d011cc639884768e4b1c944ec80a111d519f623b84711b0210cc33e4339862e090c0e882631a020ce470a8f548e6b126c24c8aca8e672ef463c80c7166d1cc621b85ba807b00f401c84548e5f01740308c40817706840e24093803a003c05d80928e5b0e9c1d7803d06b11b5e36b847080cb019402d81c88343343c0d084768d97016c365456385ba31fa179c58705e6158a197c4a7065e2ea2395c3351a0d15b6340872b0d2612ec214815d017e02f42b6472b849a1a022b6cc8b179a33442b686e28e532fcc5a3812b183d1c9e19a85d4810f009c04a80868d03150c34047258146027c49846818d0217942f088988d03151c2f287230b3a179439185e5097610a4340453386b614ca340c53b1aa617845848693152e2a1454784a3097e1adc341869917761a0453c47238bba17845514721946628bc1a18a2c880b101420c8a8e8e0b1c84382890c8e43028405188dc8e3b0e9c01e83ae8e370fac45b4715886611c40358d848e1f1784493470989f611da299c4a3076a0fe41f644d98a661362382c09f13751ba621b85a2881b178445e4403881a100c1fc88ac881b22d420688a88d3b0b2c4a845378a6e3d3234ac6e90d2a1a7451d46f3847a08c44f546e98d2a0b2c16289f68d3b0b244f6469787f222da34ac2c30d290ee61dc83648d271064202840f15811a061b48523074d19f621c872c8c1734f401c83ac89bf147c0b0445b882a10142078aa482ff0744120817e86df12e4059845b09bd066e1b7819b0a1517ee07f8027012205122e4c4491b9e03fa23cc01d08b710e4600409581220252225c25d05ed11161de84d5099a16ea216c1d1048a07ea1e3c405081e29f21c3c49909362482169c067004d0ae65bd86b681c70f1416980e31a320b5c1c382291e220ae41e3854102c6111422d812685230a446a082ef89a6087a15cc3c7070e08a416983c50a8615040b184451e22038c68c82d705de2c542e481cd0cfa12942ee82b885df0f1416980e31a320b5c15b8317070e08a478883c70a86058c2228127028a37b413a82f70cfa0bbc03780cd163a2e0c6a2857f06590bbe077813b0d02182a15cc93f144a265c1778a6681c711141e282d3070e08a47888125078e14e42a1854102c6049c21682b90bf60c2c161810b01c62c543388e7b0b922e5404f85bd0d26305a071c14501de09d460a832905ae038c17b81db1c8a003404280ff08a2125c24f8133018e03345a843c785a60e1c11483c50b3e112c0a2828f078d112e169838704520f142a18ded078f3c9c1e34387888a0f1416983871a32112c1fa824b0b5a058c0938f1105ae11e433e45ad874a174c2ac858688f3150423c445b88f219f2225c3c505a6112c22d8d19049611142a08543162a3b2409181431e22172403e809b006e16b2342c195038916b612589cc88b711141e282d30a82150c2258b1502c6049c33885ad0bf6093c78885c908b517ee34b8af68b930ca416b8b6688b7093c78885bd08b516b61e2844b05a6167c147824f078d112e0a283c505a6058c2d683871a3209dc12583170a861114788827505ee073433e83c504963c442a081270896177409e8a25132e299c568825505fa0c4c0468b6c8b5b0f14169838709970c5c6d2445b88b61722224c017001603fa1c3c387088a112222dc57f1915112609385ad017a2ed21e3cf1105ba149c0fa4387878a093c169c3c5024e058c01885fb05a60f140b18445024e1674793808b00620f1c1c342d3878a0b4c0a281f7024e058c018832b04521114123867105ee094c2fd81450112167c22d8449099609ec0e7841914460bf420942d3878a058c09382d30bf600c2340ccdd0d02112a33ecaf7144224ec19d8a628897177449f42d3878a3c9c07783c502c6111409382d3062a00c42fd84a50b3a167c1c38419127a288c6318a64870f1294224867d19ba1ad41c38499097d0e1e2f08aec85a70f140b1838705a617ec22542d3888a0f142ce859f0152151c29e80e301fe00340ba81db05ee2aac16983d71e410e1e22280bd024e16b41e28163078e10a41c380bf179d17ee2ee85e115f1038e00e80e3123115ce0468b7a899717844f1444b95ea176c57b444582ba0f121e3c5730de62bd21e2c3c50a8217ec1e28543024e0f1c222815f089608dc265444b8896132c34285df0bfa2b42342c5df15c515460ce871c8997177c4cb444b8bbe24fa222c3c70bf60f142a181270b3e0e9428c84cb0452112c2ac81951dee11142e8850a899716740af859f0a86049c18384cb0aa21a1416280971c4a2af456c86630d1702340788b7a8d0b283c50a85fd811a1a1a2a8c3070d0a1c244ac44cb924624ac46a88f3126602341da83fd058a12741e48d3b1c490f1e2fd83c50a86049c5408975011a2a2c1da83fd02be244425880a11e0a143c30a861900de1a0c2fc83c707da0d041ad83810bf9))))) (q (q (q (ReplayFast.packedGroup 6 0x14ce23d824300061ac42ce820b093617942cf83a5003615b223dc15d041504de15d813682b712e40ad847b013a14ca00dc11f00350f2624d86470d061a64340808d1bd20f2424489fd0dde2a22340c87f11261a04439456d8486257c42c897312aa0aec078856d17d637dc4b6428b85860a2a33cc5370cf20ef2105c4bb02ca082c001873f1e4e066a39fc003062e082c1218da50e571cac29c8d19056e0c5c24d85dd004a0b5c48388f9007e0c3412a82fd0aba24e42d180f10552073434f47358bba2152395c5dd11b51c8e16b8d08841712ec10581648e3717942f089788deb09242ac8d688d6317942ee897a84171bd41058003062e090c1238d0905ae357c5b7834b0b32365c6b78d430d611ae62ee85e11339082e00184cb04151576125831706961ae42ac851d038a088410f83f980b6360c0eb83650289082e1fc80030416023429c8d19081e090c2ee83130e1e0b5c01f871b094e126c25f87990d6e042c341869914c215744fb471b84960d2c35c85590a3a0714110806f013a143a105c40f0486126c2ee831304161c3e1258f1087f312ec0b283f90e1d1bee5d186fa8e1f140c37acf2700051ba62f0886087f3000c12586e907ea0fe437a870b8b5a346237ac5dd116d1ba624d84cb0bba0c4c789844311151b260c881c68d7f0c6c6b346b9832a0d2a349c3f90e751a0615d828a8cf3076410f4669832218063008bfc8cbb0afc476464189762e1439145538bca177448b428b84aa0bf41454409894e0cfa0cdc5dd0e7d000e0cd80030812154c2f084a5139e16742cf89cb13420574470833f004a26b22a9c4090336154c2ce849b0bc212944ee824310de254c20784bf011a1adc2cf86830d3226942aec3c901e23b7a2a9c40900060e942d88d07000605740cd8641094a167424d84bf0d6a1adc66e86830d32157475080250aa62eec4d5464187f2103c43344098336190424d84088c8317744e844098336100c00185dd10e2103c0ae88eb0626009422189b4880717743a2419b8336126424d8003081216742cf815d070e17845648543029a100a204c19b0936090c20480030c8205742ee82b9845a126c15c464189361774457445b8bba1cd2204c5dd130d0c6608582c31011082e221896a8337000c2f085dd0336082c56b831902ba1c3a18cc8ad094a19741978a51081216d4683420b83360c44001820b0b3a167c334845b0632073c0ae892111e2190447f431984860c64469445b84860c442528679039e100c1d28681045a09ac04f832f0c3218f41038d7b030a152c1e6845a8d0321d419f88828cf3258c4c1833f12ad19a6001814d0417090c0cd85dd000622bc4c386690bba082a334c15d1251082e116820a8cbb1674564833f0b3e284a201c13d1306292c5068ea10ca2185215cc9290417007c561419b800605740cd84030416066c121865d0b3a0c4425285e10b3e1f8c221850b126e236447b808d045a12fc15d80f10571082e001819b048619742ce84a50bc216d46838409097e1adc3418699041624dc5dd891c8417082c1978bbb1149082e206820b132119762ee85e10a06267410589448337000c32e82430b3e0e9429c803f0a32093c16e8f111dee1cac0cd86790e151976001815d0bba0faa328c3110f950fae2a1865107d6236c311893087d7082c1f5898c8ca31c6c42a419b874a16c428c870b033616262b080768abb237c5dd88e28aa7238c75089ae810f074c043452f88661ba2171c49505c51136328874e88071a4c2014429862a359a1a2c30d06890a861508588878f074433440d1863603421a3c5310ab90d1608886f4800717940018257878e1b22084c3f9151d000e2f28003085226e446e84a7093617742f08313138a270c2ce89bd0f3212fc080810b0d6e26a43418699074a2eec4db83691b59000e2f280028207126c24c8ac8814b0aec6744003868a129c1a380030b3a2c2425f86b519ba353453e4003868a0d1c2f0859f0b3a0fac24d830f094e04f454787bd13fa2a241d2854301e2139c4b88799097e073c17e810902061ad435b86bf0cba337434c82571072113422380a5000612242a9852e868f177401083eb15210d16214890b093612942ee85e1122e24542ce890f097e1adc35c869908de167c1a288ef121203c46a983a50a4a0da42d88477075a040477a43458b3a243c1a1859f11de03c42264003868e0d14001464181e20bf46ac44298bca10a231dc5a1134d10a6340842912de26e453e84a5062215540e78021111e028c1168d8b0c8216742cf863b08fe122453f89fb09471a6437744298d0212e424d84290e9a16741d2859f099a11e425189bb112225c44fe8749094a073c11682fd03d6343425f44a38936128c3ae88650e96136a3aec4a3093612fc35a86b70d1a1a0c34c8de90112051407780ff001a0ef424b842f088e0824449474d8e761d343adc5dd13891d36251849b097e1ad434682091c1510a634084bb017e10a43ad82510e9a270c432854d0e9e32323a6c2510aaa32343a688568eb7178454747598bc2280a3abc0f117d11d562f08a848ea322d42a788668e9f1d344e1823b12911d3611a822d12f11d2e4a4808d13711d2653e808d12e11d1e2a78a8e8e77177454846c9911e0fe44484651847a381411b8952808715846ed403f8306010c01f81448ac300dc2b043398386) (q (ReplayFast.packedGroup 6 0xc6c148460b8c1603fa0cfc2f5033d072e57f81ca8d7b02a429e851f0e4d18f66348cbd01563062309c2490df5179e2f088f68b271d442aa854d10dd096612c8e2881f3018c07c436784920d9a1dbc3b7152d12fe7648144897b0c4c3eb40038b3e000a239c385199110a65a78b2d08b22d0a1f4c221043a13dc0b843b78a9a2a221cdc51d0d090c3e60f84591985000e13280030e461cd2166ccc108b23062159c73108e509ee0eb8b9c8007167c00142798c262cb2001c0030eaa115c13c80210a7a0e6c2a385a1062a09640cc8429076e0b3433881db0d7a051400a82b284f31cfc0018457024a09e439d8003021a0f0439f80bd172e029c04f85930bce22da13cc0210a82066a001c0e30ebe1d541e0875d0006167c25f85030a7a0e6c0e7809f045a0c3c2538b290c3218f410381851af61d8425e827b1c460224037807105ae05141f482790a46071a3b0c4a71652337435a832f07ce15ac339474f8aaa1d3a3afc59f0e7e066c3aec54100051d6e2f088d88e9f153c4974749814e22422c9c6e3014e22d21e0c3c10e9e15043a443c18b260c8c3a7873f078226823a7c59f0e9d1d5639f82e48e9f1cec201474d8e0a21923a4c5e11349164e2f2899f0b3e1d6a01dc03b1425098e2c98262881f178420747478a8e00823a2c5e110f51cfe2f2873f02ba1cec3ac46ab8aaa1d1a121c2430d551cfe0ae859f0e691cf62d385ab11151cd639a8020841f061410744bf8a8e167c2a086b8882b105425f473b8a82008239ac5410c811c5e18287168e570c3c621470f93c22d1a255c06b02450cce25583328e170c4c2d387d68e0704146964137868a044409b41e79d42079c00c46fb8626337436d88391c2202740808dc51d2a19a2106c4b304191ac61888d8c8d43155c1104697858a33b424d4669863619a2349c67116cd19562d784768c4b2e94782444f889e38ba2c7c1c50abb190c6e8448f8b360e72221c44306e1116e12a858e889708ac00f44438f6204121c3cd430bf50ae60e8831b0895095e29081ab1a8d04162808d210441040e07d8365188a009a010c0210076040c2f2875482070574010803b0d2e110c2f0859d0b3e249c56481030aba284a010c1050042095c2ce815d0bca2c2212bc03b0caa0086082849908fa00ec00180210b3a1c0c1c3810d0626117c2d58a4b0bca00945844021820a00ec2ee802108b6150c2d08987115e0ae401f848f13a104162ee803b000604142cf80e30caa1892082c5e50076000c08280e30caa16740ae89fb14fe03c412b8c048cab057401041058bca00ec34b86930b3a041401289fb121629fc2aec3130d3d04162ae88f1124223fc08283450caa1a822aec10d0ea60c4c3588a0d0aba27c2358c6170ca6185434c8105068a292a349c6970bba00ec312c62519fa1a4a34bc00301c518962ee892889370b1417c832682130bec181862480771794001803b09361b9c320859f0b3a17845018a9701e20424602449b82ba0f02207c5dd14550f0601d85e10006038c252849b0d2e103c358859d10a604f43a986150d3222f421883c10cb11ac62ee8cda8d2f1784349819b0b3e167434b469f81e21a6a34bc8f7099624da349c10d0e7915762d58edc87d7044408688fa80770fac2cf803a866704442d58ce68077000c2a183eb0aba0574252849b01c616743498257097e00ec35b88730d060cca01dc49b097e1adc3418699020a00ec449469390b225544b9840f099515762a183eb03ea0b922a9c5ab0fad136e0e7869e83eb167c01283a5007e146416e824f1a1207d209bcea9026d0fae2a183eb02ba1294358849b0976383c207808d097e1adc3418de90e75123e29c855c87d7000c2a1849b0bba0fac2a98a9d021a0c4c349879887d7177400184a50936038c26d85a1091e103c25f86b519ba1d4c39583eb11d5123e2ee849b0e6a22fc09e810d06261d4c21887990c2a187424786990781136e2ee84a50936136c20784bf0d6a3374327875311f20d14012890689b7177424d8735021a0c4c34b8798848b091418e81d109b5113e30d86e5089d113622688568ddf08ec4bd468182220434424456d90e60b2444d453397fa1bd40ec834a8667023469989fc807725cc0468d331511004616a8249032200ec0088bfd06663bf226dcd4109ae134c75644cb81e2301223dc5c102890b6650f859d1455090e57d85a71475056e2d38e1a80071794001815b048600843aa859d0b3e150c5848a7f0b2a27ec4b782fd01e20b64517830d0576102412a890b0d3e0c7c0e686fb05ed0b66121815b0006008425d801b02c9090e0ae824300060c5c0ad847b048e12942f082d9124e284c2ce808b15920cfc528447b8486056c221c5dd0bc22b5a121c24307ea000c125870b0486056c2ee8cfc8487000c265815d0006090c29c844308f6116a221c5dd02b624a418984db0886294a26dc70f000511ee2d0803f0ab9082e2f2889882b711ec0ad85e504ad056e105815b048612e4001831f09b6167c2ca8d5f0d820784762801b04c5136e0ad847b0c810f266fb84250b0d056e299847b0416000c2f284a502b616742cf849b097e1adc00d83c882b714cc001820b08f6056c04685dd094a179424d84db1521056e25285e5063e126c70688910b3a224c25f86b50d6e1a3434c859f074a21cc2d880f10792111c08f842f02b5) (ReplayFast.packedGroup 6 0x17b416381cd062e0bba3adc03f0389158e0cf8563074917260ae85e50e8e142c2e484190b3a1af43acc4b3067d17260ae833b0bc9024e18e8ef301261722361c209088d17d624282bb04450b962fa82cb05920b922fac5b3058a132c079841905961cda1d1c3a31a391446361851089b7136c026815f11ed000e00185f48837000c20d475580062f6a3a8c0031c0d075600181d48e8f000c4434745800621b239fc00311cd1cee00188c68e6f000c44b473580062afa398c00315a91c6e00189b28e1f000c4f946fb8006293a377c00314891bae0018a368dd3000c53546e780062aca35ec00311751ae60018ac68d6f000c49a46b580062972357c00315291aa600189da8d33000c578467b80061cda33ac003123519ce00189248c83000c481462d800623d22f8c0031225179e00189428bcb000c42845e180062a0a2eec00314ed16ce0018aa08aa7000c4ad453180062842285c00310f1140e0018a1c89fb000c50044db8006289a265c0031451131e001885e8977000c4b344a78006235a252c00312ed128600189988933000c4c7448b8006266a242c00314ad111e0018a8c8863000c45944198006232220ac00313a9104e00189c0858f000c4f442a780062b4a146c0031259088e0018a16830f000c573414980062ae209ac0031145035e00189c680d3000c4be404d800601345158a2702c61cc2026c00310f612cc513806908ae12d4261816307ea280c09a89f502160afc75086190c2e17e43298a190142088c1bd841d142605241048f3709de035c026867b0c5a2e9c2eb828c81af035c6f581868447000c43d8a2700d2058c501813513ea0afc7508cdd0cc23be44ae84b50986282c2138071098e026209ac22300d204d40808dad1a421212111c003144e01a42da84b5026a040423a842f08ca287c0b18a03098621ec259813d083a284c50c8e311d0505b616a85d4826b000c708861708de186430480690b6a289c0b18a03096a130c1fa887b05aa17540b68139026a03bc1928e5e82db01c42958a0a80d321ec18984b3028e288c0868e210c32185c30486a50446280c2ce8595143e1f5c218833308ba16942eb89f505aa104c0ba8d6d028a0224147806902da269416386af0462027c5d88b8b026203520b6cddf06360abc12e81231b720174113853114b20582034c069054e14d40b6867088270d6c2d2859505621de42f842238006058c513417189a605c4111440f876a1aa4593440d86e230cc27d85d4881308dc2fe430986121bbc55144059a9201fc04d44038e1e100c667838b1979100e1c78b0e819f2cbc63c80cf16e50f9e0648bb083f707ec1e0c00318a90af600182bc82133824084432f8006177c55c422b8e66032c0698b2483f7000c44b885f045621b20e9c1d3012a07ea18ac00310da214467188b28063000c0184309847a08dc4ce41df8006077a16cc4cf022e0b62018c54300610c0e0018f3081e7000c07942e58006225c0798a0085b3355c1ce42b3845a25ba0c0c0030301083e118830319be39f2105c49d1a65081e001803110d9077e2f188c6833f000c0184115822a16ac5cd419997462c620c4c2fd0ce900ee355803a823f048415940a585922faa01dc9c30a9a26ea010c237047a236200dc7050bb9000e2f2801b0e76000c320401f833e17aa001c0030e76007c010801b0e7d008600d85e6803f1d1c0108f2700360f0401f85e100420b7400f8ba919ba1ad42e284a7028e1cec00d82d9007610540cc8a0b0aa61af407140218e76006c207401f80361cec3a2401b803e1cec00d87470e35006e2f085e5003e1cec25d86fb0b3a062424c802100360f9c547401b8e7612ec00f86fb0b3a06240ef8021040e03c424c82fd0d6a1adc3238699088e122c08f801b014a1cd2103c01f0e761b9c20284ca83bf007c172419b89fa0ac20c4c01f0e7617943a84021803e1cec105401f8e760624010854702ba1d6c00f859d031200842a387590932099401f84a10e7610247938199128e25a420c832e8313007c2ce873b04ca077401f802102ba3c9c0cc81890bc20bf43f1893711d2095415d8309093203c426d41898bc2007c13281dd007e00840cc873b041e06220ccc0a90a420b740ae83150b6606643aa8f53065a017412e85611aba1af40914189803e3c9c16e80210a7a066c2ce873b0dd209ac31f81888337178439d815d0a16007c2ce840d0812008405488890b66158a00fc73b03361cec00f80210a8e1ae417e8503027a091c6848f11056e129412a86eb06161854323826d01de051404485e10bda077c3fa8672803f1cec201801f033705740cd401f8e76140c01085470d7208b42f0801f0ce5062604f831105fa08b40e7841304a609543f18207062a0f5c0c447598e7617844c846e98e7617844ee44a18e761ba2206c73b0819035e05080d716350ee6292841f09420d3c1a883a700c2001c6a883b91be91d266a0839c8bbb21943a4884a894b17842ee420f88121f8a08fc6390db6129417e89c306221aac0e785d90cae169412982550e6a3bcc08f831d013a083c15a455385b223dc4fa83110aa517762ee8a6c8eab0ac40cc80a88ea3178454b46418c821d6239ac5e114711cc62ef8a02882b126420a46418b3e1902391c4b10fb9136624984d883eb150c0fa46fb8c823b62131c3c1134503ae07582628523))) (q (ReplayFast.packedGroup 6 0x95405d40c79aa617542d88505078a1c3439686e7000604dc37740858eea15ec2c180f3007e160417282df010a06042de8c49195a329427180c9167a06a46338051195e1344134837b0086327a042c0f305be0b94042814509721dd42c18581018e35cc08e8df105b104761ef85410809031e0638de105c63522063cdf10e1a3c6c3b08caa810b09d4079814309720b7c172809d018e1694042894102fa158407f4085897210cc38a849708ea0d940a9808505ed031e04e80c70b3232ac4a08cff1b323bac282872f1b5e32a46328c9d06f61aca063cf1b1955013e22380a3082500360b28775001a0f1404e80f3009e0f0406580c701861bd41d282e5030216f416f8b7d194a2cf42b0860f0232044460b81551ea23aca08cc6eb046e12ea027c0f3009e1bac38784bb060e126c2ef86630dd218c41d285410dea1bec38f871a809f0f1408885ab009d02ee0788696809f013c17285bd05be3202027c03f0b3a149c1d285410dea013c60985d11d55013e102816b1ada0512006c775013a04fc25c80f3007e0034027800b0ac2050416f85270175013e079803f03f61dd402780150a8214e476483bd028a094c24b40538b3a150422484be809f115c3ba804f0b3a0e942a08595099a16c423c80ff0caa068423b89cd079a010a027c77505ca0b7c0878c390282302c6878d1f00ee06bc0278c7709ce0dec2888c7c801b00fc0fd84570eea054c08e8119001a0f540b882e505be043c61c81411a1e347c03b81af18ee139c1bd8c7d00a614420b8c59d01fe2aac5b58144801b00fc006856102820b7c1d284cd0ec505060e5810e827f12e418f86f51dfe0464079813f02e2135421b84970a820ef209fc1d716cd043e0e081c30ac20d22014c185005203cc0ae85e480531dd42a18028814b1a341044029830a0294014815d0c8102960ae84a68053061408787750b9215040528028821f057431640a5811a05743394029830a057417e82bb0eea17242a0803f0a72029458a8aab00521cfc33681cf045a196c17b862f06520cac58582c08053150433982fd04aa0c5c17b81cd03ae0c3404d80290ac2043c31786370cae1a242408d330519043e12585390cf60bf40f58f27048e16a4087864505161adc1cd834a821f0c3415d82550db6193c32b8be50512121c09f8141021e17642f786d8814b0bf415d82550eea0514077827504da1914325864d0c9e18d4308865b0e7e0c5c79382f7048e073418680a50b5207b432b867517ca0a240bb8529021e33bc58241858eea37542598541027a061416b82230312353c30a854304c6131c3a286510a15098e2a1854104c614c43b6855284c712cc07385a50ac506263a386fb0e361c3c13586150c62150c0c484ba84470b5c25982230e8e142c3aa80e68447061416b84b30a8204f418a8d4f0c2a088c16384cb0ca2150c2454223867616a41318ce304450c5637d871b04d618642fc820909090b5e0c2814701e6167c3aa8314830b346416b8d1905ba150c01f85c90a72092c18b84b30a820614312834b0ab21bd40ca851d043e0fe419641858dd2061426546258eee1bec25d86b5011a127431284848eef12cc6a7833b0c2a14c42a985030d06023424e8d330445105604f80a108290c0e18184fc8eeb067c02a46c385ea2dd2332c0f104aa0aec13686450d1a1b0a082c1051bb111ce54f84730cca2d0a3b8cc3114d91dbe08681111201180618d86008edb088c31182628a4b149421185010e591da602a87690bc6226a3b5c5db0bc629ea3b4c5db00a91d9e28e816089e3306c64e812f168513be3b384ef09e231aa3b3cccb09ea31ca34ec69d11360afc44547658552168a152c79b054a3102188c3070622104a3b1caab12311d860a485a90ddd1d7e1368eed17d51d76034822d01ad1cee3a28737046607ec2a180548e1b325c6508389194d1b0607984fc8ccb0e0c5a54473871e11ca174c2e9054d194e2f18aba8c9331ac63a8459181117b62a689d885d3153c2a689c8854f0ba45428163054d0ba62f68acf0bbe0ba456b89270b3e167426d833f159117b62f685df0b3a2b5a2f6c5ed0bbe2b5a2f6cac90b3e136c0788649130a14fc2f64649854e167c26d815f124e015404b8ac08bdb0a9c2cf84db02be249c0f38a510b2a12d426184270b6a137c0b642e982be0a9a02ac73b00aa057c4294253886610e407f40558ca6226418285ed0eba049c3af88cb0b3a165445e80f103ce22242da80550cca185c24d883904521d84360809d04bd0156329875f11961d7409385ed1132167445e80f103ce22242da8595058a0c14324805505d2094c360849b0cc2337431c8e111072040404e86550e1a21bc35888b48e1b0c6c38646c18ec20c6c360819d1ea51d86226853b05aa31fa3afc6530bbe22623aec653113217b419f88bd0b3a177c46545ed89b6194c2f688988ca7058c39d45ed8bbe167c465444588d6111424b44a1974a3a0a026c04d11b2057c250404d894201340b18978809b26542ce8991067e167c026414b89660c4c5d9814a867f0b14078882684b30b3c12c424782ba179a103c247049e058c10342ef8bb6167c20c427984f23052143c10d022224120efc19f03bd06162e480e70b4a158c19f825502160c2c15d8d4f0c2e194c14381850c2a067c018824f06760c2c09e82550d32122c2cc82fd0ca2) (q (ReplayFast.packedGroup 6 0x1f40718565001a35040298751026a159400680531b6e0a540b7811d0bbe013c5df413580a60d9c08e85a70bbe013c5eb411d89160b1c3118186821f01046a98565001a004c03f81551a9103ce2a08d2681af15046a980d708a6051206bc5431d9103561d58b770005031e59080028177067c034409781e601a2045c343000501a604580691c1d022e034808b0e6d01a6034809705de1dd204bc025012d027e231848308c1025e00682ef00d301a439b8e0f0117014c0ef408581060b4a034c0690eea00942e4406980d2176c20c406980d2093404585c880d301a42e484c701161dd40ae80850bc901a60a685c8800701a40b18135033e1504001407b830637b40f7406980d217740af806914e212bc44680031212027c189861b0dca01ec2d285d90a9a02ea03dc06900f6038c4848313111a29c404f861b0dca12bc04b85d90b4e043c30c85f90142031c1f7847f0b3a04fc34f8a72818f01a44468a710006101c05dc54114f1025e03489090bba223403d80e3021a29c405080030a9a175c53c8421012e0f8c05d8b9b0f62307205dcbfb015a2f2a04bcbd1015a309203dc069000601ec2a3896c80f701a4001807b012e29e204fc0691e0a242204bc06905fe177203dc1dd00d2177425a8a71095e223400184070a9a08ec3b58b0d0b3e057c054803f12120f742d88f050142084c1898619136e388c2fc806f07e20654290835b038e0b5433e4003813e01a403d8a790006150c4b6400380d2027c538888d00f629e4537808d012e242478286150d06014c001820b14e5025e0af8096813f058c04bc0690bba01ec3ba824f00d2177403d8f11001901ee063816300d2057c484888d14de07cc538406980d201ec04f85e3064615042a388a512fe24742ef810f027e025c557409f82be01a203dc11d0bbe043a034c0bb00a60cba001c00302c601a2001c003021e177c2ed896d0a8629e2034c00300d200c409a40038966043c001861500f604d42ef8b290bba035c78980b680f7000c30a814880070efc08781dd02a6000c09a85df011a1774164833b01aa05ac0a28ec9028e000c17e81350c620774189813d05a23c4c06b875d00f6027c0e7826f03ca099c5c6416b821e0efc0a980030bbe177419d80d5059204d40468143084a2ab41688b7882a7058c08785a10bbe077401f863113f2223417e833b011a03543b58a790b3214e41ce865b136e1bd41248767032e16246f741499c2204043a98ea101c6035425a843308ca16dc198410f8292043c53d414982c60522087c149021e057c48f410f8ca6150408788a6823b057c2f18053023a247209fc59f00a6136c2f189f880a7014c2b2813f001a150c2cf8541007e0e940af859d02c614e42ca85d302a61bd40ca816b049216b20b5c4230b06163a029c5430b3e014c1d285830afe17542838ef680a7159409f800d00a615040fa87a90492130c25b859d0a7204fc2a1859f0b2a054e1908153028a12340ed819882a72c54349413f8a4e054a029c13f0aca014c00681538a720f5c0b6414185aa0492029c57b027e150c02985950ef2167c3ad4053828215042a1859f0502014c38841418a8216742ca8525073904fe28c83a4823b167c19184db0b3a2ad419f83c50237109c586410f9552194c2a18981011a08dc3438ab081ab035451681630ddd03661da872281ab036406a88fc81b3057c37740d581b2051c2ef80d51491036606c85e3148d036637784210a8628f451f88810812258206ac0d50b3e27ba06ac8fd0dde16745868a41067e290a063c5650177067c09a40b78bb60032042c085040d028e012800c810b084c21840298bbe122a00cc4150e7e028c146400d8eea00a40068e0f010a1cdc2cf8543057a0062042c7471c1e167c2ce80850a161af409b83c4810b0e9428c85410452050439d40198e6e1d1c1808e0f0b3e167428580bb0d7900360148185001a031c018877500321b0425286eb0576095417e8085074a15042ce85e10d5e04dc07886650ebe0f142098df70bb90216132803f0dd60aec2f884a505be16cc2d4808508260c7c1248bb1190202d4087821505523baa042c6eb0b6616a40e780b7088d00663ba808501e60af43ba830700320b7c06a80d88233122c0c387390e61035612a80d501120514077869681ab126c3338609058a035434b806f01de04ac0a28bbf0da609e206cc5df0dd10066183849b0cc60b142a0859d003212ec37d868b0d6900662ce8541074a0c1c24d86670c12198c32386310cc2193c079801901de03c40a284990d72022408d8345044a04741e28df70d51021607985530e1e0afc77c86610cce1a443048085074a15042ce85310a06354c046811b0666036400183c507ea146a063c029030a1dd41148031078204642a080f3018e04fc11b85df09160e942ce85270ab212642c38137084a37dc1e2413f81e615042f883c1063e14e408c8229007e031c0a983c5097204fc23c80b306de2aac1de856105ee355c10a8e9d0739054e12a82bb026e1b84357854b0b3a0d2c72e82df032a043a0a0c5590791031e27e82370aa500363ba8543001902160798302801b00a400687750b0205940798583010a0e942a0859d1aa6050406382490bea013c05181d4823b1b9c2ee80030dde0c1c08e414184521c1c12481b90622100c37385dd00061bbc08ec2bd0177) (ReplayFast.packedGroup 6 0x460ae8013005216cc034809709960c1c0cf8011058e08c424d86610d1a061c03482090a821d42008c013005216cc034830705ca067c0088245091608dc71286670c1215040c4809d023100a62ef8069005200c41e0819f04520644008831d009e10cc25c8ef3092e15040c2404f80d200a401883c1033e08a4223804f02d60f1422180d3016e2d0a018c03100d1013e2ef804e8053177c034819f0126013c2a085e1048e02dc014813b04922cc205bc54100d200442b08dd1031204ea027c069009e067a049c069033e05ac027c5290a8204ec2a0801101ee09140c48249032202da009c0530175004605d815d012e004402983028023014c00880970d5e05940098541028a178424e804f09720b62009c5410286004435780b3012e05942f0849d009e004c049404f80220b9435780f1078a3ac4027413b806208fa008c2d702ca02cc02980f1058a0be403485410062004418385df064e122c39885730cc5004603482370021013e0b28069027601bc0b5804f0032342a16bc0530bbe1a62159c451113d05360a682b2857b05d46ae427b996a2d1c0f68cc2846b08d444d8871046601520e5c27b0396082c1038b3a84f7325459b824b1945072e59a81cb1931093e5a68cd10396082c0fa8cd5197e366c66541fb85f21c5a0e7c37908da0aba087c5db021d04e61aa80c6813f0af435d408381a6027a03ac16b0271009e20e834f06a20e9c08e806100ea001c0138d51010609ea084cc8f190607946444029884a0066211841f03f6150c00c80530a5201a404b82d705ca093c18383170052389433081cf021218e40468d8b0e690c5e2ef82c6849f1594127800c85af01a42b2800d047e093e0c88249016e1c6211fc4470bc212943118412816f00fc0b281c51b06004a00cc24f1e22093c0fd842300d202dc0ae80bd00322ed205bc54303f6108c20f831702ba369411f8069016e122c0c385fd0e6107ee2a182d6802307ec252801100510b5e294832d0af2107c21182d70656059216bc229065607ec0c88dc5012e004c6c182d6865b108c059432b84523c42194c4af014230dc782432181d23b0218fc31b03a23b5a065c31501960c3e1878cd2862b2f5c5cb8459178d0c460a18102861b2a44050891686032f345e381ef17a50bfe5e18bc703ca2f4a177cb8705c72dfc0f28b8085af0a3c0e242d39682077c5a242a99976331c0f68b4880ff01fc15442cd8b2216e2160ccd703ca330211ac6f3138a08d45514085886631040428496857b169c3b842a987a60ef2152c27708910a3625a8d3885170f8c20d428987fa0fec02a428380160d5a13ccc2d0ad6308213aca3902162452137cc15193a1164655426d84560152135c1ab035a0242134c4231619099e0b18068849b073c395863f0d6108fe05b85e68293052448781630d6d05262ef89390bc6014c49b40fd847e0932077c069093e12dc25a884b1122049c077814904ce224c07e83b901a604343a986190c2e17e4352809f08ba12242cb85d707e6029c43284d318522fec6654263883a35420a4c0ef0a821da2077c0ef04d203f607e876881df03bc07ec2670b3a224a077c069096e212c18984b5024e098c44980fd02920514077883284d309ac134889284d7014c131426980a6223c044849104d20d040a1845484d3226c0348891076a12d409384b7109604342d383130ea6117c30a847d0d060f2a133c069096a049c2cf88730b2a03c425b884b06261a6c3eb8833093a169415b888f0baa1484366426380d212d4093889b0b4e12dc25e884a84bf0b34658424d86f60d8a001c3930005092e1c68002848f102c001422b8802000a111c3ff000508561fb80028427105c001420b8716000a103c389000507d61c2800283df0e0c00141ed8702000a0f2c37f0005077e1be800283b70d8400141d586be000a0e5c38f000505de0bb8cc881af34ac06b41a1896a0a920cec2f90d2d06660058336832f12cc3094189849214ca0c2c0830cf106065d08bf5023905f6213811c825f04bc65040e79b0a10cc36b40719546039c75086170d4a1dd42d08af306662be425a807081cf015426d830b15463a8466e866109360afc22d8af90eea12d425980e70b4a09f40a383090a8e14bc23884750a7e01ac23c812080e31dd415f810b0b42130c57988cb0966052c411807101de000c0a2841d01122b5c574849d094105de613845919ad05c616a8f3c82df0eb4048841d0ced05b62de873d173505ae038800282b3297c00141558b361b32036c50900da0dda067c22b0e660f9c59740b5819e02d45774153930e08dc543414d846e2c1a0a4c56d058a0b2c43e41358e4a183442a4103826a040c13c413f8a9e17b209ac28304f104be5538b46823b100c1d88002821f178c48b4103825a04bc59540f389b60b241628aa281af11b46df821c81a70d7400140a38aca028a066c73d024d02d606980cd16f102ce2b2800c81230ebc239800280fb01ac057401384921594006831d00d2024403e825f03220bdc38c81d7018a158400940918aca003418e8151012208540ce8748812301f405980b50aca003418e8053012e15040a2867902b20d946ab85a280fb159400681910d421802027c5410aca00346a980d701e6043c02780910205013e2a080d701e6043c0208565001a0c7402982e500d2170404d8b151dfe)))) (q (q (ReplayFast.packedGroup 6 0x5820b7c28902de02da095c1bd035e1574110410b850e2994085893c82530944226808481f70a0c1b940e78a8216841a9408b8582333202ccb4f00960164669820b034a330202cc16b016e012c0948bf501d6109c70086d11a42039c2c28cc103fe08840458868809733340258b4f037a38ac0d781b71926330463a8c5b00b213d407d861f0abe36440c68bd703fa1b2a07dcbdf1c2e2e240ee8280809733340f681f903ea33046558cd306aa0d4c1cf8bff001e03ec7008b8917f233640958c2b035a36e463a804b17ad07e60f6813119822ffc5fc41f785520b4c10581f5196500c60188a91058628c20f7c9c313ae23a44f187e713b9072e2ef89308393176c54841b5889a0944084419b83363272042c085191d069e60d8c1903ca309a0d2c0b30de1068e1158215016d068613d81a1167e077c5a141a184f607d41058cb0833f08f411988468337329c0f28c96831f313c0bd41898dc601520c3c055054e0ff4574418597e22fbc0f28bf682ff29b42f18a3a82fb306c0968bf082df101c1534165844609b20b0c161016e0a9c2038a7c82c3058402a83fb1121058620883fd151d057e2968d030e11009e0138cb5196207bc65e4027804e330c0f28cce804f077c1038cc8801b009c006413f84d2003209cc263001904ce146800c80db01b4006411b8efe003208cc465001903ee3cd800c808f011c00640eb896a0032074c4b70019035e0af800c81ab108400640cf883a0032063c4c30019023e260800c810b320c1258b3280cb36fc2368220808700240c8808f008601941e181951b3101960068043011e15140048193032205fc0af8065010a065426b4085801a051404a84b509aa11e2032c00d096a346c0424043801a023c004819504820644051815f018e033c21681a70346069409283c51b961a5407d804300ca006436340cf801a0024047815f032602540c88125032a135c21d8261028603b2063c00d0a8a06540c98241032205fc0e885bd0b86149c2c8846d05ee086438080770271023e00481950a76023a059cb0d0019023e0068009032a064c120819102fe028c0e8815f0d2a0b7c067808f092a0bdc10b8087087203a421d85c30165023e006815f014609040048191032a064c6cc800d05be1a5406381251a3612d40478144818f031c00640cf801a00240c880a305be1a540ca8193048207440af82f101d60a8406a8d311b0e063c232846d019d0356006824102be051404a82610b76031e05984b508e902ce1e280b301f50216129847480c7079460d40438d2a033a004c00d00c6057c2a38009010a035425a824100860c84760805d092e03840a28d6b140e0882021c00d0a8e035406380430231031e006856100e6035c44e839706d2031a06bc00d096a035a08cc52f1ac1035600680a305be1a542a1815f078a04942de80fb048202ce2de81250166305c64083eb047a0a1a059c1250486027c0ad823d18150216006808500c6028c00482df0d2a151c0af80cf096a02cc0bf82410382035408c879b086613e419841199ada07e40a240d5801a12d408c8103188203fa067c3c5024a16f413740b3801a12d405d8d530f36227422280151a49021603180a300120b7c2a180851b3602ca042c0630146002416f808509f602ca042c00d010a018c05180090a8e057c06a817f04820e6416f8695018e0f1409285bd163e033c07dc73d0d02305a063c00d096a0dac06380d78a7e11e42fd40d580c6028c00482df0165031e00684b5086616646f8849702c20eec1b240b384820722042c0630146002416f86950a8e150c04280c70a5a02ca063c08505be1a542a184fb016502166a980fb06a9002600480c700860212063c00d0a7614042ce815f06da05fc1c3813e810b002429d85470b3a354c2a184fb02f90026006853b099a151c2ce8d530b2a150c03180a302be002405d85d309f2137c042811b0249021623b84f1078a10a40f6825e801300340af80850a76002409f40858ac2167402d8386801300340af80a300c6151c2ce8d530ac2002429d8521099a139c2e2854303ba155c2ea8427036601cc2fd8085096a11e2042c3c5024a05dc1e884e30a261b143108e1704bd0026006853b0a420904586872d078a04946e88109027e0c042ab81770c92097c004830e80c700340e8815f0636151c031859d0a76354c04285610c86089c27b850101750216031853b0a8e16746a982b90636074421a85fb028a07dc10f8d2b063e13dc05d406385720c6c0e882f71a823d140bf83c700c61d9415c817f078e3d142a385370482150c0e8831b1a82021406b85ff056204cc06380d4826713dc37640c7801a016c06384c11a9202ea06ac00d0a8602540e98145036a06cc063816f084d031e06a83af06a9018e00680631b7217ec2d781a081770eb406340b58d460032042c00d096a0212059c427039500960698c1a802301bc099400d802202ec012800c802302cc05d400d817615940b280110019007e2ff801e80cb033c05a80651ad5058e0338d2e8147058c05180ba82bb30342b78c10827f09046b4413b82d6388a08cc4391ac103f609f874081ef340c0cd852c816f02dc13385df111d02de13388af00a601542f1888e812f178c02a409390c6099c2ef885880d3058c051404f90e2083445b4031857e0b2c52d4029821a052a009c05901f9) (q (ReplayFast.packedGroup 6 0x3c0738721145e147465b82470d39004e2ed82c905860b2c2e385cb0b8a00d426d859b006e16dc2ab84d9000a05543768535054e25e4075849708ce0a8c35f805504a2113423589c30c4632246308c8f09de004c0af403781a2270c66b86d50d56336201ac00f016500ce5cb8bbf025a2e3a015c0a3057a00940d781bf005603dc2e782b080570f1401281af036e06fc0de81250056306c60c8c0f180630240ef81d509ca307c01986270c42078c70b8b6503ba0f741404033974e36440fe86ac80570f141f5802f187e31ec6448c8318c213941628035031d009607180158176035c15e802b030a069c00a812d03360b4416e8036802b009c05d80d7057a069c0158185002a08a4007812d021a066c0d5802f004a0b3c2b0814500ee0f747648769029600240f6402f821a044447d810b047a1a02012c0bb0b8a0b540cd85d5025a069c01282ab067100ae00a8027001e038c05d8dd3034e043406b8daf00b60bfc11480a302860bbc06180550d02212c0cf8239063e211200ac027021202ec05183c5006606c405d8daf00be374c0dc819b00a200ac00a80ab0c7a0794635402b9836079460c4015817606e40cd8dd300a236bc00a8039001e00bc01582e2805f18ac05d8daf00b60bfc02f804900f202c46588c6b005e05a408385f2816301e431486030c4e18840f280d318d231340b484e3005a17bc0bc811303ba02c40fe81b480a302ec6d7805b05fe017c0248c59199232f46138c7102ce139401a866b0c4e18ac33786211c2e05ec0ee8265089210fc1a683bf0502041c17780790be500ce05183c5017604240dc81b10352066c0ab814d057a35740a8820505fe09f40198bef03ca2fc2019c15b19623144635803309da014471e415b83ca13ac0ed8c4d18d210ac6e141578176332462c8cbd17ee31c4019812d0c3e309c2af8d5d1b2a09f4102414d829a07940be414d983204b45f7410f821e25140a5c5df042d047e07180d3006104162a1854108f503e606780b281cb0c3c18a83e5199a036e2d38134803f0ac400f8d7680830efc02040d584420c6c10f82f503ae33cc2a840a5816630ca045c3a9034102060ae85750ae2308203fc2c309d101a60ab860701ae2452033c2c503f5018e27d852c80af169c2d58a52809f1dbc13f40318062171400780a301660f142ef814a8063014c01880a3152100c60c681470a86263445b82370a822b0c0c3808d09921c940278543131a023411b830706461814317866101ba07a4712806f02e60adc018819104920702027ccdd1d42065a020cc151942329c64e8ca900ae15a41454019884e003e06b80a3009e00640528d21001e01040b182490441010606a80191bae00546a5400f80d201fc020800f009e0064031808b1a42019c38c40638082003c0458063001e013c00c8d350492348407287030c8603fc2a18ded04ee071a03fc06308a201a6047849680c70104007801900c601a42c280bb17f601ac2348d2d01d613340a2807f092d01a6027800f0082018c03480f901b602e46a18f0101021a9a06dc063009e003c020806901f20064381808a80d300642be8559072202ea031c57901b6003c03481030082013c00c82211a42018a06dc1451ad6019c052c041001e022e2bf80ba80d309240274063835a02ea020c0d500320d54020814500322132007c00f0032013c06a8e010255003e00c80d50a2a013c00c855d001e01a403b40378b7a022c0bb825f02b6018a007c01900a6003c1e2804f04921574082810905fe00dc0ba82ef018615e438c8dc5035616f434e826e801f013c00c82490aba041437a806900ee003c08f81910e3101a60c98718804b012402e8c19004a306c2708c26809f028c02780690a86080a027c0a30032035403481cb11ba242c0278705029a05ac1fa80db014a18120e5c1cb00a608262ef81348397013c06a814d00d200640b583f501b6181434680530bbe24a410488ea829b01a44868053039501a62a180bd009e053425980690626035400c816b07ea0864170813b0e9a25344e4808d01ba014c30482150cce389210cc21912e208c44a64219846e08b44dd414d803203540b583f506263a7c0a68237046208642a1894a843300640b583f50626390c30c85f90142143c04484b3076a0fb41ad80d5003205145ff857f05fd0536034831301aa00640b583f50142143c74f85430e9608340a6404f809e0864051884a84330864027c0d5016e01a411283f50bbe014c027422587ea219410688908447177c05187048433177c0298854823f03ac08f4217821e245210ac13505961c12105c0eb1cb5081e0368d1300d60ad2065c0a301de031a062c0c5072e032c14b40c9965a03245cb41f992620ff449441f589aa0d2a0f6c917046223aa049c543012507ae2c5833c839b177c07741a58b7a13fc2dc85910559068e0d18186832f065c52d418787ea02cc05180e307ea05840c380530297052c06b890c82972a442d3810d0e16384454486170b421a942fb89fd04e20b242e6835b029614340378090830f038c0b08307030e06945ae861519ba18c433085df116e2b0c2a1898d011a08dc17d8e25044a07ac24d803113b2073435f8a1a834b177c0c6c0d71261061e029816182de06340518161034a2b842ef81870b3e167406b84db15b60cfc49741a587ea02ca0c6c0a30bc6) (ReplayFast.packedGroup 6 0x3143b44007802a023c004800101d61374262800706ea148c6f1806500d60a9400b8547089a273200bc1610e51001e07580e90926124408e8e470ac201cc26684cf059e09dc1398125028a03b47458007010e152200ac08f001214a42a08d5304161cb438385010b0d002600a800900e603ac0748491002e062c2df80eb01d2062c0dc814501d203ac09282930532013c03f40178922002400b81b9002a01cc2948031011e00f400080eb078a03a42c380af074e16642ab845309a6041407240178002168416f80eb078a00040048015011e03a40dc849309221be400b8161035606fc0d98073003a0e9c187845300b20a6c14a814519c219c200ec491007a03ac6888d1308aa357c07a81d2802f058407580e9024a02b414c805d053e2f340278016802b00240758ba1078a06fc05280148013023c00e811d012200040758009069e1ec42a08769005200d46d18e928013007408e8009004e05842298728804f00740488027000200b4280802f03ea134a017c57b05e500b601880e90b0e092405e804717aa175c5eb4027803a0004075808f012214146db401d811e000401380eb003a2c7c1e28009005a0c3c07480bd000200bc1358161016a06ec2968d5b01a900be18d8249035a0ad417a8290805b03ac00081ea803b03ac28b8001003a009e2d082de803b03ac1e28001001200740138063037619a437f8161002e2f32013c30f011605841a7826b0852356c127816b16d2164a00ec0eb01d200c428e81bb0a5219a41b880e4802f03a406d8cd28013023c07580e902ea02b4004812505320a4c14f801d002e0a74000808b06aa03a40dd852902c2017c5e682210312176c09a401781d203ac092829905260a7c0048017003b03ac27d8206802f02d4047808b08a6368c0a2400981d6007400b834f17f6002200ec01701d203ac0ba845306aa002407580e909560074092829d05260a640ba85a1028a07c41478dfc802f03ac074849108aa00dc05d4009811e0242000c00101d600b400484fb06ea174c1ca8d1300d6009a004c001005a03ac047806d092600240258379095a174400b806102060a140e340098baa03ac0748141011e0022016c0eb0057002c206402780a6023c2498311025e0f840b04001811e167407580e900a6011428b8091000234740154001808a16740758517074e0f7c022858b0b3a03ac28b872d0e3a02442e8807701d2014c2ab859f0a8e00fc29e87430d9a0f5c06f8d4304ae00040e1825103fa009c02a85e301dd009e0208081004e333c5c18bcd0ace00b403c8cc5018231ba013c0eb01d2009c017408189b60aec3f1404581d60f1403b859d00a60c3c0b080090ba602040458103008a0d5c28f80a8810301dc07580090b3a03a402983a30a5600aa004c0090ba901de047859d00ee03ac074852b02ea0e9c1ac80eb01d2167403b852b024a0b542ea853d07ad01de07580e902ea0af41ab808f011501a6162865c80af015c347404f815a05d40918d75053a087400e814503a2026a023c1350446177c42580a70e99002600480d7008e013c08e8729008a050c21a8d431d25013e02980550bc6032a023c0090122014c262804700aa15ac2b78cd4808f002406b800b0166014c0b081991c3204741ef8145086a350c16a8027019100be2b78278804f009c085400985aa0b740044027880e013a004c0c701d216542ce859f037206ac05983c50016014c0048547004e1a04017804f09e6042a013c3c500a60adc04087e309b6013401385ab00d1009e12a8055046e1b8409b83b680130f140b08d531cb6322c1a38d5f005e308c0048081180e08040f782e88017174c00580470122009c2ce8d1c808f002c2e9808501ae15741d08047035606e411085d3001600942b0807700ba155c23b4047808e035c05e40478016174c0428047037206ac05881fe808f0b74007809903720e8400585d3004a042417f804701860bbc6d5805d0ba211da058c00f017d026600585d3010b003c21383d90175011e02a85e310c9008e21e84968017008c0238373002e002c21a8084808f008c2e98047023a0dcc005859d06ad011e5d0802381d6031c007842705aa03ac06b80470866174408c8715024230ec01183cf092d011e2e880470372035c16d80850892375c04c82d505b60b7405880e70bc602aa04cc00f01620152042c00f084e0f740a240478132003c2138047028a174c1ed825b0109011e06b82db008d026606b82db04520264023c449091a162405c8703008d0266114800f084e348416d85d30132051412d807b0389011e690800f05ba174c079812904a2011c0e240f3801e151c21340ab90e602ac42540e78bc621fa058c16b169e175c5a640ab8eb2224a052cda3109a051203fc67105ed017e05f8d0106360fa202dc031151d016627f85d11b6d014603f8a6d059628e2025c4671a2901263b98dfa8073171401c85e9039100a62e2876902d6004c05983c5018e03a4014810e8073177c5474035842605945744013806a028c0094035806a028c2e285db059603cc54d85a1152e035c385810e806f01ac6ba40358b9600d42e28541006e14a40078ccf0062162c6db8c350a0a33541f18cc8806f003c08f80a50346330a01ac5cb0b8e150466b852900b22e7c294804a8027176c16182cb0b9617140098695147204fc2a085a1091e))) (q (ReplayFast.packedGroup 6 0x28430a847f094501d62578083076a23bc0a488d1093a010403582fd0dba0bb417382eb1e0501c60258065800e16742cf81170cbe3702003c0a3078a035c003402980ea00a2007c5e30071001e05a800f009e014c258806d060a01942a380f90126001c0554065809e003c04386190bf2182403684b1007201e4022c07100ca025c01b80930136011205ac0b5016601d404185e3150d02d62a380f9000e024c059831300ea12c403680aa80eb178c0e440738a5605c201ac03f00e60072011c59d1aa500060008022805b01d40164007800e00d401640b3800e043a058c00703dd02be003816e815b001c0b240ab827600b2053c15900590296003827481430ca4016409f861a00b2038c00700e102760b5802c81371ce4016403b800e00ea04cc20f0059025e00380fc812700b400383088043001c010802c8123001c3a7408f800e3672046c0070899022e0008ec4810f3a0c0164085800211e2041c1f300590206003818880ff3c14016407d800e357a03ccf37005901de712802c80e708dc016406d814200b2035c08d005901960038a6c80c703740164061800e156a02fc0070a91016600387e280af001c54b4055800e2452029c0071289014600389c2809f001c551404d800e136a025c001092d011e0038978808b001c4ce4041847600b201fc23d005900f600380be8073001c15340318002031a016c031014600b406b884a805b001c000803101461da42cf80c7005a02dc02a813d062612cc2ce88930b2a12744488225076a15340218d9d1abe078424b842f081e387c32c809d0c3a1b7c75085d910fe1694108403799ca010a016c02d0063001c04b402d800e028c3b48007000200b408d802b024e028c44880d300aa15340058ccb0aae15dc2ea402d81f200b40518031001616d463f80a88063001c3b4402d805a028c43f80310b3e035c05540318b3a00b2017c001023500b600380a30ed100a60188e12804f00c401c401f86261c4a00ec0070099005e018892e802b00c456d400f80622ba2006c58d056500261858318800f000400780c68003028c00f8009001a00c400e80a1002e0c4c003800101d60f14074810d1c42186c3728015024a16f434e873d182d007e004800d0062007405080ef000203a4104401d801a00c400b80090626001c00080eb078a007441c861b0dca043400f80ef004e0054438844b0125009e07580e9024a05b200ac49f1b8a3a5400a401f8012007441c861b0dca127c18980eb078a000400680310c2e1a9400f85d90b4a18642fc8f37089e043400385430a82261c0a98a53049a00544e8401f821a003c189854b0bae155404187d70a52161c1148249138a277c033863a803b0034018800f002e001c2ef801301de2ef411585290d9d003600b8009000e000407583c501d2003409285bd003a04540bf810d00262e5200ec001001200740508768803b00e4016400d801a00b4006800900021da40508038801b007400483130002009c30d86e50e26003407e85df007500360048313003a009c30d86e501d60f1400087d70e26152c3b486190c12005c003831b003e064411382210bd6377c0ec81d10452073c2a48517002e00240038001011e1b3c0488301001a01bc56e8e6b15e5007e07583c50012000400e810d002e001c5cd801f0a0e36da013c009062603ac71d83c4803f03ac00f401d802e00241898007000203ac1e280e9093e16942d3801d00da0ac403e84ab01c20974157831b046a03f409a8bb717822e4412887690262151c0b08e22803b03ac1e285a70b4a00241898001093e00740808027005e053c01486190a9617e43b480371c262a8c79b82a70a8e0c2403380d109b500de07583c50b4e005c00480010bc6072420381f302b22a1c0678bcc805f03ac1e285a7005b002400080e90ed2028418685e31c2500a62eb801717a9009e07583c50b4e005c00080e9017e03f409a8bd4803b03ac1e285a70b4a005c003800101d236a405f80fd026a007422c8bc8803b03a405f80fd026a2e6200bc00701d603a405e80ad003a005c6d48026802f03a405e802d0436001c00b8028805b007400380eb01d202b415880298012027441c86190bf2009c018800101d6127c01485d7019a3cdc2a080568053002404e88390c361b9407480bd0492003c00e831301d61c4c2a585870a5204ac58f80a503ed009e00e80eb01d202b404e8009000e00041e288390c361b940138287013e014460b402780120c4c00080eb0bc6090c0e4854d0e25007607580e9015a190c05e8007000216f418d801d002e009c6bb8ebb059a13e47a281830d92157474584cd0926152409c84ce804f03ac00085bd01d2377200ec0e9017a03ac2de831b0436069200ac19104920c6c07580e91b520abc056822e801300240e680090bbe0054018800f01d60f1400485a7000e000407480130a861504468890b07fa188c65288dd0b7a155c00bc0eb01d209246e286a7015a1b0a00ac00101d2043a004c00101d2043c00080e9122e215404789310a86150446d81f9125208dc31188eb0492322a003c00901d6001c0478015014a00940df808a802b03ac07d8180800f023c004800101d6001c0dc80150e0e0f7c0a28277054a133c689401583760242003c007002a023c004800101d60f1407484931aa60f7c3d0814504ee367c6b680ff1a86) (q (ReplayFast.packedGroup 5 0x2b40558229011a001400080030a7a002c03684b10a9601842ab83ef003e03441d985a7099e04cc071400583220c6c29e81470d4e338411082f503ae33cc15a8259000a13e403d86848023011c005807f0c32182403680af0072023c02f820d013614d402882290d4d003e0058547006e02bc01c803b076a0282006c5df0001002e00080a3004d001e2ed800080071714000c0d70002028c01480a3000202cc00683b50146002c00384a90062000c1fa80870c3218242fc83ef0106028c0008044801b028c0058007095200c400183f50002003401c8053019e0c1404e80ab064a0122006c0a30062178c001400b800201b4059400387ea00040038a91009e027c48b8dfb0c3219fc2fc800b150e033c04e80d3014e159c001400b80022a44041804e8003035c006859f0016028c00384570b3a16540008043007a00ec05e801b17a90036005800f0bc60042000c07d03c2012c000800d0ded00462cf800708ae013406b859d058a00440218035003a019c0358149060e008a008c59f009a0b1417c80a3000e115c01e80bd010202c404c809117a9002e2ce800708ae00bc01580310c66009429080a8800f001c008802f0016028c1e2853d01520cd463f4011800e00c400c852b0022005c010801480471d5c24d4021800e028c1e2803100e6006200bc00701460f1400b803100320d6c02080110b3e035c1fa859d004601cc183803302920084078819d04aa178c02c4033810e01b4258861919ba17e433083ed09360ed401f80388047178c0264017800e028c1e280650116004401180d7008200c400c83f50b3a167c30580bb028a01bc0448ec91ad601cc1838ec108ee1744019801500da01a401080630c12199c24d8077119d00562f1800701ae16742cf804d00b2005c00a80f103cd010600380310032028c1e2859d0b3e14fc29d859509be021419a836900b9004600380a3002200e402080470146016c01883f50b3e035c021805500a200ec06c4041802200e400380a30b3a015c24e805b00620fd403580d700ca0154025842f0df90046008854d000e035c05183c500620064008854b0076010429d81950799004600380310032028c1e2859d0b3e01c44fe8a8900ea14fc29d859509be0da42d8872708ee0adc08080d7121a03c401183130966004405d407581ae028c038804192e2001c05183c5121a12cc53e806b00821674544859f13fa00c400c80f100e628c415d88cd1a9d01c600380310032028c1e2859d0b3e01c421b843900ea14fc29d84df06d216c402ec4770c16008c0a280bb00ba025203ac071085e001c01883f5014616742cf80d700ea27ec53f890b00fe) (ReplayFast.packedGroup 2 0xa30006000406b80b28003028c00380010026002c258813d028e00340028059014a39d430a86170c3a1a0c237802d005e0cec0578039009a0ed42d08057093a00242208e1e800b002c03684b1062601fc30c861b0bf21b940078011005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23028 : (runProg 6 (evenMask 217) (s23028,get4 s23028 0) p23028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h126 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s23028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,Z5603,Z1155,Z1155⟩,⟨Z2037,Z7311,Z2037,Z2037⟩,Z3384⟩,⟨⟨(R u65 Z232 65),(R Z4839 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z5719,Z1369,Z1369⟩,⟨(R u45 Z2301 45),Z7641,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3671⟩,⟨⟨Z512,(R Z5250 u103 103),Z512,Z512⟩,⟨(R u29 Z1554 29),Z6057,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),(R Z4022 u72 72)⟩,⟨⟨(R u84 Z923 84),Z5470,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1822,(R (R Z7002 u44 44) u108 108),Z1822,Z1822⟩,(R u118 Z2879 118),Z4432⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4639 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z5638,Z1197,Z1197⟩,⟨Z2070,Z7371,Z2070,Z2070⟩,Z3489⟩,⟨⟨Z309,(R Z4862 u72 72),Z309,Z309⟩,⟨Z1400,Z5744,Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R (R Z7705 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3715⟩,⟨⟨(R Z559 u76 76),Z5278,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1604 u127 127),(R (R Z6724 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u84 Z2663 84),Z4203⟩,⟨⟨Z988,Z5512,Z988,Z988⟩,⟨Z1857,Z7085,Z1857,Z1857⟩,(R u126 (R u122 Z2991 122) 126),Z4476⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4711,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1228 84),Z5665,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2145,Z7508,Z2145,Z2145⟩,Z3543⟩,⟨⟨Z354,(R Z4889 u72 72),Z354,Z354⟩,⟨Z1420,(R Z5792 u103 103),Z1420,Z1420⟩,⟨(R u80 Z2470 80),(R (R Z7752 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3773⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5303,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,Z6846,Z1712,Z1712⟩,(R u126 (R u118 Z2774 118) 126),Z4239⟩,⟨⟨(R u84 Z1036 84),Z5537,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1925,Z7124,Z1925,Z1925⟩,(R Z3050 u127 127),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4809 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z5690,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2213 u44 44),(R (R Z7571 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3614⟩,⟨⟨(R u65 Z434 65),Z5226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),(R Z5824 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2525 49),Z3883⟩,⟨⟨(R u80 Z813 80),Z5444,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1774,Z6897,Z1774,Z1774⟩,(R (R Z2838 u103 103) u127 127),Z4360⟩,⟨⟨Z1101,Z5572,Z1101,Z1101⟩,⟨(R Z1972 u110 110),Z7206,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u64 (R u63 Z3272 63) 64),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4604,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1170,Z5612,Z1170,Z1170⟩,⟨Z2041,(R (R Z7325 u44 44) u108 108),Z2041,Z2041⟩,Z3395⟩,⟨⟨Z247,(R Z4845 u72 72),Z247,Z247⟩,⟨Z1382,(R Z5725 u103 103),Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R (R Z7653 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3677⟩,⟨⟨(R u12 Z517 12),Z5258,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1564 29),Z6401,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),(R Z4031 u72 72)⟩,⟨⟨Z954,(R Z5482 u103 103),Z954,Z954⟩,⟨Z1830,(R (R Z7020 u44 44) u108 108),Z1830,Z1830⟩,(R (R Z2916 u58 58) u61 61),(R Z4439 u103 103)⟩⟩,⟨⟨⟨Z35,Z4658,Z35,Z35⟩,⟨Z1201,Z5644,Z1201,Z1201⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7379 u44 44) u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3501⟩,⟨⟨Z321,(R (R Z4868 u72 72) u103 103),Z321,Z321⟩,⟨Z1404,Z5758,Z1404,Z1404⟩,⟨(R u45 Z2393 45),(R (R Z7714 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3733⟩,⟨⟨(R Z563 u76 76),Z5282,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1638 80),(R (R Z6741 u44 44) u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u84 Z2673 84),Z4214⟩,⟨⟨(R u84 Z1021 84),Z5521,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1866 u108 108),Z7091,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u63 Z3006 63),Z4496⟩⟩,⟨⟨⟨Z88,(R Z4772 u72 72),Z88,Z88⟩,⟨(R u84 Z1234 84),Z5669,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7520,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3566⟩,⟨⟨Z360,(R Z4895 u72 72),Z360,Z360⟩,⟨(R u12 Z1429 12),Z5798,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u49 Z2497 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3830⟩,⟨⟨(R Z746 u16 16),Z5420,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1735,Z6861,Z1735,Z1735⟩,(R u118 (R Z2783 u114 114) 118),Z4244⟩,⟨⟨(R u84 Z1040 84),(R Z5551 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1948 u54 54),Z7141,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3061,Z4531⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4819 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,Z5698,Z1321,Z1321⟩,⟨Z2230,(R (R Z7590 u44 44) u108 108),Z2230,Z2230⟩,Z3619⟩,⟨⟨(R u65 Z447 65),Z5231,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z5832 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2576 49),(R Z3983 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z6947,Z1799,Z1799⟩,Z2846,Z4382⟩,⟨⟨(R Z1118 u54 54),Z5578,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1996,Z7239,Z1996,Z1996⟩,(R u64 Z3282 64),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4622 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1175,Z5620,Z1175,Z1175⟩,⟨Z2046,Z7337,Z2046,Z2046⟩,Z3437⟩,⟨⟨(R u78 Z281 78),(R (R Z4851 u72 72) u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1388,(R Z5729 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R (R Z7669 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3684⟩,⟨⟨(R u12 Z522 12),Z5262,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6541 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2651 u20 20),(R Z4036 u72 72)⟩,⟨⟨(R u84 Z967 84),Z5490,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1840 u44 44),Z7049,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2934 113),Z4451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1209,(R Z5655 u103 103),Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z7490,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3528⟩,⟨⟨Z326,(R (R Z4877 u72 72) u103 103),Z326,Z326⟩,⟨Z1410,(R Z5765 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2397 45),(R (R Z7734 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3741⟩,⟨⟨(R u12 Z579 12),(R Z5289 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6821,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u118 (R u113 Z2708 113) 118),(R Z4223 u103 103)⟩,⟨⟨(R u84 Z1027 84),Z5526,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1870 u108 108),Z7107,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3033,Z4504⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4779 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1251 u72 72),Z5676,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u122 Z2172 122),(R (R Z7532 u44 44) u108 108),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3574⟩,⟨⟨Z369,Z5211,Z369,Z369⟩,⟨(R u84 Z1444 84),Z5804,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2513 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3860⟩,⟨⟨(R u80 Z755 80),Z5426,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,Z6885,Z1751,Z1751⟩,Z2797,Z4326⟩,⟨⟨(R u93 Z1070 93),Z5556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u118 Z1953 118),Z7150,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u122 Z3082 122),Z4536⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4823 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1332 u58 58),(R Z5709 u103 103),(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R Z2236 u108 108),(R (R Z7612 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3635⟩,⟨⟨(R u12 Z475 12),Z5238,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5844,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2588 49),(R Z4006 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),Z6960,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u64 Z2858 64),Z4403⟩,⟨⟨Z1124,Z5589,Z1124,Z1124⟩,⟨Z2002,(R (R Z7258 u44 44) u108 108),Z2002,Z2002⟩,Z3320,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4634 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1192,(R Z5628 u103 103),Z1192,Z1192⟩,⟨Z2050,(R (R Z7355 u44 44) u108 108),Z2050,Z2050⟩,Z3464⟩,⟨⟨(R u78 Z293 78),(R Z4855 u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1392,Z5738,Z1392,Z1392⟩,⟨(R u45 Z2330 45),Z7691,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3708⟩,⟨⟨Z551,Z5271,Z551,Z551⟩,⟨(R u93 Z1582 93),Z6713,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2659,Z4194⟩,⟨⟨(R u84 Z971 84),Z5499,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1850,Z7064,Z1850,Z1850⟩,(R u126 (R u122 Z2978 122) 126),Z4456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4698,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1216,Z5659,Z1216,Z1216⟩,⟨(R u109 Z2122 109),Z7501,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3536⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4883 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,Z5780,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z7744,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3760⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5295,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6832 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u126 (R u118 Z2762 118) 126),Z4234⟩,⟨⟨(R u84 Z1032 84),Z5533,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1906 109),Z7116,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3046 u127 127),Z4518⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4802 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z5683 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z7546 u44 44) u108 108),Z2209,Z2209⟩,Z3591⟩,⟨⟨(R Z377 u16 16),Z5218,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1452,(R Z5817 u103 103),Z1452,Z1452⟩,⟨(R u113 Z2517 113),(R (R Z7828 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3875⟩,⟨⟨(R u80 Z759 80),Z5437,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1763 u114 114),Z6891,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2820,Z4352⟩,⟨⟨(R u93 Z1083 93),(R Z5563 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u118 Z1962 118),Z7177,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u63 (R Z3237 u61 61) 63),Z4542⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4833 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u122 Z1353 122),Z5713,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2240 u108 108),Z7635,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3649⟩,⟨⟨(R u78 Z502 78),Z5244,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1501 29),Z5857,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),(R Z4014 u72 72)⟩,⟨⟨(R Z906 u20 20),Z5460,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),Z6984,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u118 Z2869 118),Z4412⟩,⟨⟨(R u118 Z1140 118),Z5598,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2032,(R (R Z7276 u44 44) u108 108),Z2032,Z2032⟩,Z3335,Z4579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1158,Z5604,Z1158,Z1158⟩,⟨Z2038,(R (R Z7313 u44 44) u108 108),Z2038,Z2038⟩,Z3385⟩,⟨⟨(R u65 Z233 65),(R Z4840 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R (R Z7645 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3672⟩,⟨⟨(R u12 Z513 12),Z5253,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1555 29),(R (R Z6073 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),(R Z4023 u72 72)⟩,⟨⟨(R Z934 u114 114),Z5474,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1824,(R (R Z7009 u44 44) u108 108),Z1824,Z1824⟩,(R u118 Z2882 118),Z4434⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4640 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1198,Z5639,Z1198,Z1198⟩,⟨Z2073,Z7373,Z2073,Z2073⟩,Z3496⟩,⟨⟨Z310,(R Z4863 u72 72),Z310,Z310⟩,⟨Z1401,Z5747,Z1401,Z1401⟩,⟨(R u45 Z2384 45),Z7706,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3716⟩,⟨⟨(R Z560 u76 76),Z5279,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,Z6736,Z1606,Z1606⟩,(R u84 Z2664 84),Z4206⟩,⟨⟨(R u84 Z1017 84),Z5516,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1860,Z7086,Z1860,Z1860⟩,(R u122 (R Z2996 u114 114) 122),(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,Z5666,Z1229,Z1229⟩,⟨(R (R Z2157 u44 44) u58 58),Z7510,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3545⟩,⟨⟨Z356,(R Z4890 u72 72),Z356,Z356⟩,⟨(R u12 Z1423 12),(R Z5793 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R (R (R Z2482 u108 108) u110 110) u128 128),(R (R Z7769 u44 44) u108 108),(R (R (R Z2482 u108 108) u110 110) u128 128),(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,Z3793⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5304,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1723,(R (R Z6849 u44 44) u108 108),Z1723,Z1723⟩,(R u126 (R u118 Z2775 118) 126),Z4240⟩,⟨⟨(R u84 Z1037 84),Z5538,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1937,(R (R Z7130 u44 44) u108 108),Z1937,Z1937⟩,(R Z3051 u127 127),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4810 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5693,Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z7580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3615⟩,⟨⟨(R u65 Z440 65),Z5228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R Z5825 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2526 49),Z3884⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5445,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1788,Z6921,Z1788,Z1788⟩,(R (R Z2839 u103 103) u127 127),Z4370⟩,⟨⟨Z1107,Z5573,Z1107,Z1107⟩,⟨Z1983,(R (R Z7208 u44 44) u108 108),Z1983,Z1983⟩,(R u64 (R u63 Z3273 63) 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4606,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1172,Z5613,Z1172,Z1172⟩,⟨Z2043,Z7332,Z2043,Z2043⟩,Z3432⟩,⟨⟨Z259,(R Z4846 u72 72),Z259,Z259⟩,⟨Z1383,(R Z5726 u103 103),Z1383,Z1383⟩,⟨(R u45 Z2308 45),(R (R Z7660 u44 44) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3679⟩,⟨⟨(R u12 Z518 12),Z5259,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1565 29),Z6449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2626,(R Z4032 u72 72)⟩,⟨⟨(R Z957 u20 20),(R Z5483 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,Z7041,Z1831,Z1831⟩,(R u122 (R u113 Z2921 113) 122),Z4442⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4659,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,Z5647,Z1203,Z1203⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7381 u44 44) u108 108),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3505⟩,⟨⟨Z322,(R Z4870 u72 72),Z322,Z322⟩,⟨Z1406,(R Z5762 u103 103),Z1406,Z1406⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7716 u44 44) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3735⟩,⟨⟨(R u12 Z567 12),(R Z5286 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1640 80),(R (R Z6757 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u84 Z2674 84),Z4215⟩,⟨⟨(R u84 Z1023 84),Z5522,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1867,Z7095,Z1867,Z1867⟩,(R u63 Z3018 63),Z4498⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4773 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,Z5673,Z1236,Z1236⟩,⟨(R Z2161 u58 58),Z7522,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3568⟩,⟨⟨Z363,(R Z4898 u72 72),Z363,Z363⟩,⟨(R u12 Z1432 12),Z5799,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u49 Z2505 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3833⟩,⟨⟨(R Z747 u16 16),Z5422,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1736,(R (R Z6863 u44 44) u108 108),Z1736,Z1736⟩,Z2787,Z4314⟩,⟨⟨(R u84 Z1041 84),Z5552,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1949 u54 54),Z7143,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u64 Z3070 64),Z4533⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4820 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1329 u58 58),Z5699,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2231,(R (R Z7598 u44 44) u108 108),Z2231,Z2231⟩,Z3620⟩,⟨⟨(R u65 Z452 65),Z5232,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1478 29),Z5838,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2578 49),(R Z3990 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z6948,Z1800,Z1800⟩,(R u64 Z2848 64),Z4384⟩,⟨⟨(R Z1119 u54 54),Z5581,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1998,Z7240,Z1998,Z1998⟩,(R u64 Z3284 64),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4623 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1178,Z5621,Z1178,Z1178⟩,⟨Z2047,Z7341,Z2047,Z2047⟩,Z3460⟩,⟨⟨(R u78 Z282 78),(R Z4852 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R u109 Z2319 109),(R (R Z7671 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3688⟩,⟨⟨Z525,Z5263,Z525,Z525⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6573 u44 44) u108 108),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R Z2652 u20 20),(R Z4038 u72 72)⟩,⟨⟨(R u84 Z968 84),Z5494,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1843 u44 44),Z7056,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2939 113),Z4452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1210,Z5656,Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z7491,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3530⟩,⟨⟨Z340,(R (R Z4878 u72 72) u103 103),Z340,Z340⟩,⟨Z1411,Z5769,Z1411,Z1411⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7739,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3756⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5292,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6822 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u118 (R u113 Z2713 113) 118),Z4226⟩,⟨⟨(R u84 Z1029 84),Z5527,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,Z7110,Z1871,Z1871⟩,Z3034,Z4514⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4780 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z5677,Z1254,Z1254⟩,⟨(R u122 Z2182 122),Z7533,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3575⟩,⟨⟨Z372,Z5213,Z372,Z372⟩,⟨Z1446,Z5807,Z1446,Z1446⟩,⟨(R u113 Z2514 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3861⟩,⟨⟨(R u80 Z756 80),Z5427,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1759 u114 114),Z6887,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u63 Z2802 63),Z4332⟩,⟨⟨(R u93 Z1076 93),(R Z5560 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R (R Z7152 u44 44) u108 108),Z1954,Z1954⟩,(R u122 Z3093 122),Z4538⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4827 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u122 Z1337 122),Z5710,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R Z2237 u108 108),(R (R Z7614 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3641⟩,⟨⟨(R u78 Z491 78),Z5241,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1490 93),Z5847,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2589 49),(R Z4007 u72 72)⟩,⟨⟨Z883,Z5457,Z883,Z883⟩,⟨(R Z1813 u103 103),Z6971,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2859,Z4404⟩,⟨⟨(R u118 Z1125 118),Z5593,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2003,(R (R Z7265 u44 44) u108 108),Z2003,Z2003⟩,Z3325,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4635 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R Z5629 u103 103),Z1193,Z1193⟩,⟨Z2051,(R (R Z7363 u44 44) u108 108),Z2051,Z2051⟩,Z3465⟩,⟨⟨(R Z296 u72 72),(R Z4856 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1393,Z5739,Z1393,Z1393⟩,⟨(R u45 Z2331 45),Z7697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3710⟩,⟨⟨Z555,Z5272,Z555,Z555⟩,⟨(R u93 Z1590 93),Z6719,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2660,Z4195⟩,⟨⟨(R u84 Z972 84),Z5500,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1851,Z7066,Z1851,Z1851⟩,(R u126 (R u122 Z2979 122) 126),Z4460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1217,Z5660,Z1217,Z1217⟩,⟨(R u109 Z2128 109),Z7502,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3538⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4884 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z5783,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2435,Z7746,Z2435,Z2435⟩,Z3761⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5298,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6833,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 Z2764 118),Z4235⟩,⟨⟨(R u84 Z1033 84),(R Z5534 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1917 109),Z7119,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3047 u127 127),Z4519⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4803 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R Z5684 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),(R (R Z7550 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3595⟩,⟨⟨(R Z378 u16 16),Z5219,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1454 84),(R Z5819 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u113 Z2518 113),Z3880⟩,⟨⟨(R Z776 u77 77),Z5438,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,(R (R Z2834 u103 103) u127 127),Z4354⟩,⟨⟨Z1091,Z5567,Z1091,Z1091⟩,⟨Z1963,(R (R Z7181 u44 44) u108 108),Z1963,Z1963⟩,(R u64 (R u63 Z3269 63) 64),Z4543⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4834 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u94 94),Z5714,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2241,(R (R Z7636 u44 44) u108 108),Z2241,Z2241⟩,Z3651⟩,⟨⟨(R u78 Z503 78),Z5247,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1502 29),Z5863,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2604 113),(R Z4015 u72 72)⟩,⟨⟨(R Z907 u20 20),Z5461,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R (R Z6985 u44 44) u108 108),Z1818,Z1818⟩,(R u118 Z2870 118),Z4422⟩,⟨⟨(R Z1142 u94 94),Z5599,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2033,Z7307,Z2033,Z2033⟩,Z3339,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,Z5605,Z1167,Z1167⟩,⟨Z2039,Z7314,Z2039,Z2039⟩,Z3392⟩,⟨⟨(R u65 Z239 65),(R Z4843 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,Z5721,Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z7648,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3674⟩,⟨⟨(R u12 Z515 12),Z5254,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1556 29),Z6077,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),(R Z4027 u72 72)⟩,⟨⟨Z936,Z5477,Z936,Z936⟩,⟨Z1825,Z7012,Z1825,Z1825⟩,Z2885,Z4435⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,Z5640,Z1199,Z1199⟩,⟨(R (R Z2078 u72 72) u103 103),Z7375,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3498⟩,⟨⟨Z314,(R Z4864 u72 72),Z314,Z314⟩,⟨Z1402,(R Z5753 u103 103),Z1402,Z1402⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7710,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3719⟩,⟨⟨(R Z561 u76 76),Z5280,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u64 Z1624 64),Z6737,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2671,Z4210⟩,⟨⟨(R u84 Z1018 84),Z5517,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1863,(R (R Z7088 u44 44) u108 108),Z1863,Z1863⟩,Z2999,Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4769 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1231,Z5667,Z1231,Z1231⟩,⟨(R Z2158 u44 44),Z7513,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3563⟩,⟨⟨Z357,(R Z4891 u72 72),Z357,Z357⟩,⟨(R u12 Z1425 12),Z5796,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2490 49),Z7772,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3794⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5307,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1729,Z6854,Z1729,Z1729⟩,(R u118 Z2776 118),Z4242⟩,⟨⟨(R u84 Z1038 84),Z5539,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1945 u54 54),Z7133,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3052,Z4526⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4815 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨Z2215,(R (R Z7581 u44 44) u108 108),Z2215,Z2215⟩,Z3616⟩,⟨⟨(R u65 Z441 65),Z5229,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),(R Z5828 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),Z3885⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5448,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1789,(R (R Z6925 u44 44) u108 108),Z1789,Z1789⟩,Z2840,Z4374⟩,⟨⟨Z1116,Z5574,Z1116,Z1116⟩,⟨Z1984,Z7227,Z1984,Z1984⟩,(R u64 (R u63 Z3274 63) 64),(R Z4559 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4607,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1173,Z5618,Z1173,Z1173⟩,⟨Z2044,Z7335,Z2044,Z2044⟩,Z3433⟩,⟨⟨Z263,(R Z4849 u72 72),Z263,Z263⟩,⟨Z1384,(R Z5727 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2310 45),Z7663,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3680⟩,⟨⟨(R u12 Z519 12),(R Z5260 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6485,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2628,(R Z4034 u72 72)⟩,⟨⟨(R Z959 u20 20),(R Z5485 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,Z7042,Z1834,Z1834⟩,(R u122 (R u113 Z2927 113) 122),Z4446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1204,Z5653,Z1204,Z1204⟩,⟨(R Z2082 u72 72),Z7384,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3506⟩,⟨⟨Z323,(R Z4872 u72 72),Z323,Z323⟩,⟨Z1407,(R Z5763 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z7721,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3737⟩,⟨⟨(R u12 Z568 12),(R Z5287 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u80 Z1649 80),(R (R Z6772 u44 44) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2675 u114 114),Z4216⟩,⟨⟨(R u84 Z1024 84),Z5523,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1868 u108 108),Z7096,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3028,Z4500⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4774 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1238 84),Z5674,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z7524 u44 44) u108 108),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3569⟩,⟨⟨Z365,Z5208,Z365,Z365⟩,⟨Z1440,Z5802,Z1440,Z1440⟩,⟨(R u113 Z2511 113),(R (R Z7780 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨(R Z748 u16 16),(R Z5423 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1737,(R (R Z6865 u44 44) u108 108),Z1737,Z1737⟩,(R u63 Z2795 63),Z4318⟩,⟨⟨Z1042,Z5554,Z1042,Z1042⟩,⟨(R Z1950 u54 54),(R (R Z7145 u44 44) u108 108),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R Z3076 u44 44) u58 58),Z4534⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4821 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u58 58),Z5702,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2232,(R (R Z7605 u44 44) u108 108),Z2232,Z2232⟩,Z3632⟩,⟨⟨(R Z455 u77 77),Z5235,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1480 29),Z5839,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u49 Z2579 49),(R Z3998 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5454,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1801,Z6950,Z1801,Z1801⟩,(R u64 Z2849 64),(R Z4390 u103 103)⟩,⟨⟨(R Z1120 u54 54),Z5587,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1999,(R (R Z7241 u44 44) u108 108),Z1999,Z1999⟩,Z3317,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4627 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z5626 u103 103),Z1186,Z1186⟩,⟨Z2048,(R (R Z7346 u44 44) u108 108),Z2048,Z2048⟩,Z3462⟩,⟨⟨(R u78 Z290 78),(R Z4853 u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1390,Z5733,Z1390,Z1390⟩,⟨(R u109 Z2322 109),Z7689,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3689⟩,⟨⟨Z531,Z5264,Z531,Z531⟩,⟨(R u93 Z1580 93),Z6613,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2653 u20 20),(R Z4039 u72 72)⟩,⟨⟨(R u84 Z969 84),Z5495,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,Z7057,Z1847,Z1847⟩,(R u126 (R u122 Z2973 122) 126),Z4454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4695,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1211,Z5657,Z1211,Z1211⟩,⟨(R u109 Z2116 109),Z7492,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3531⟩,⟨⟨Z343,(R (R Z4879 u72 72) u103 103),Z343,Z343⟩,⟨Z1412,Z5770,Z1412,Z1412⟩,⟨(R u109 Z2409 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3758⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5293,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u118 (R u113 Z2714 113) 118),Z4227⟩,⟨⟨(R u84 Z1030 84),Z5529,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1873 45),(R (R Z7111 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3035,Z4515⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4781 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R Z5681 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2184 u108 108) u110 110),Z7535,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3579⟩,⟨⟨(R Z374 u16 16),Z5216,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1448 84),Z5808,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2515 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3866⟩,⟨⟨(R u80 Z757 80),Z5432,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1761 u114 114),Z6888,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u63 Z2807 63),Z4350⟩,⟨⟨(R u93 Z1077 93),(R Z5561 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,(R (R Z7154 u44 44) u108 108),Z1957,Z1957⟩,(R (R Z3103 u108 108) u128 128),Z4539⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4829 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u122 Z1343 122),Z5711,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R Z2238 u108 108),(R (R Z7616 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3642⟩,⟨⟨(R u78 Z492 78),Z5242,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1493 93),Z5853,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2591 49),(R Z4010 u72 72)⟩,⟨⟨Z900,Z5458,Z900,Z900⟩,⟨(R Z1814 u103 103),Z6974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u64 Z2860 64),Z4406⟩,⟨⟨(R u118 Z1131 118),Z5594,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2030,Z7268,Z2030,Z2030⟩,Z3328,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4636 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,Z5633,Z1195,Z1195⟩,⟨Z2067,Z7368,Z2067,Z2067⟩,Z3467⟩,⟨⟨Z300,(R Z4859 u72 72),Z300,Z300⟩,⟨Z1394,Z5740,Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R (R Z7698 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3712⟩,⟨⟨Z556,Z5273,Z556,Z556⟩,⟨(R u93 Z1591 93),Z6720,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u84 Z2661 84),Z4198⟩,⟨⟨Z980,Z5503,Z980,Z980⟩,⟨Z1854,Z7082,Z1854,Z1854⟩,(R u126 (R u122 Z2984 122) 126),Z4470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4700,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1221,Z5663,Z1221,Z1221⟩,⟨Z2133,Z7503,Z2133,Z2133⟩,Z3540⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4885 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1417,(R Z5790 u103 103),Z1417,Z1417⟩,⟨(R u64 Z2449 64),(R (R Z7748 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3763⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5299,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6837,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u126 (R u118 Z2768 118) 126),Z4236⟩,⟨⟨(R u84 Z1034 84),Z5535,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1920 u103 103),Z7120,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3048 u127 127),(R Z4521 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4807 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5688,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),Z7567,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3596⟩,⟨⟨(R Z379 u16 16),Z5224,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1457 84),(R Z5820 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u113 Z2519 113),Z3881⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5439,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1770,(R (R Z6894 u44 44) u108 108),Z1770,Z1770⟩,(R Z2835 u127 127),Z4356⟩,⟨⟨Z1095,Z5568,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z7182,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u64 (R u63 Z3270 63) 64),Z4544⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4835 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R Z5717 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z7637,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3652⟩,⟨⟨(R u78 Z504 78),Z5248,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1505 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u84 Z920 84),Z5468,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1819,Z6990,Z1819,Z1819⟩,Z2872,Z4426⟩,⟨⟨Z1148,(R Z5600 u103 103),Z1148,Z1148⟩,⟨Z2034,Z7308,Z2034,Z2034⟩,Z3373,(R Z4590 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4603,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1169,(R Z5609 u103 103),Z1169,Z1169⟩,⟨Z2040,Z7324,Z2040,Z2040⟩,Z3393⟩,⟨⟨(R Z244 u77 77),(R Z4844 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1381,Z5722,Z1381,Z1381⟩,⟨(R u45 Z2305 45),Z7652,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3675⟩,⟨⟨(R u12 Z516 12),Z5255,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6189,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2616 113),(R Z4030 u72 72)⟩,⟨⟨Z953,Z5478,Z953,Z953⟩,⟨Z1828,(R (R Z7016 u44 44) u108 108),Z1828,Z1828⟩,(R Z2891 u128 128),(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z5643,Z1200,Z1200⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7377 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3500⟩,⟨⟨Z320,(R Z4865 u72 72),Z320,Z320⟩,⟨Z1403,Z5757,Z1403,Z1403⟩,⟨(R u45 Z2386 45),(R (R Z7712 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3724⟩,⟨⟨(R Z562 u76 76),Z5281,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1627 u16 16),Z6740,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u84 Z2672 84),Z4211⟩,⟨⟨(R u84 Z1019 84),Z5518,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1865 u108 108),Z7089,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u63 Z3005 63),Z4495⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4770 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1232 84),Z5668,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z7515 u44 44) u108 108),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3564⟩,⟨⟨Z359,(R Z4894 u72 72),Z359,Z359⟩,⟨Z1426,Z5797,Z1426,Z1426⟩,⟨(R u49 Z2493 49),Z7774,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3803⟩,⟨⟨Z724,Z5419,Z724,Z724⟩,⟨Z1730,(R (R Z6856 u44 44) u108 108),Z1730,Z1730⟩,(R u126 (R u118 Z2780 118) 126),Z4243⟩,⟨⟨(R u84 Z1039 84),Z5546,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1947 u54 54),(R (R Z7138 u44 44) u108 108),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u64 Z3059 64),Z4527⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4818 u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,Z5695,Z1315,Z1315⟩,⟨Z2229,Z7586,Z2229,Z2229⟩,Z3617⟩,⟨⟨(R u65 Z446 65),Z5230,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R Z5829 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2575,(R Z3982 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,Z6946,Z1791,Z1791⟩,(R u64 Z2845 64),Z4378⟩,⟨⟨(R Z1117 u54 54),Z5577,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1987,(R (R Z7231 u44 44) u108 108),Z1987,Z1987⟩,(R u64 Z3281 64),(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1174,Z5619,Z1174,Z1174⟩,⟨Z2045,(R (R Z7336 u44 44) u108 108),Z2045,Z2045⟩,Z3434⟩,⟨⟨(R Z269 u14 14),(R Z4850 u72 72),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1385,(R Z5728 u103 103),Z1385,Z1385⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7667 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3682⟩,⟨⟨(R u12 Z520 12),Z5261,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1567 29),Z6517,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2649,(R Z4035 u72 72)⟩,⟨⟨(R Z960 u20 20),Z5489,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R (R Z7046 u44 44) u108 108),Z1837,Z1837⟩,(R u122 (R u113 Z2928 113) 122),Z4450⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,Z5654,Z1205,Z1205⟩,⟨Z2083,Z7489,Z2083,Z2083⟩,Z3527⟩,⟨⟨Z325,(R Z4873 u72 72),Z325,Z325⟩,⟨Z1408,(R Z5764 u103 103),Z1408,Z1408⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7728,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3738⟩,⟨⟨(R u12 Z573 12),(R Z5288 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6818,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2705 u54 54) u61 61),Z4219⟩,⟨⟨(R u84 Z1025 84),Z5525,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1869 u108 108),(R (R Z7100 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3029,Z4502⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4778 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1245 84),Z5675,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u122 Z2170 122),Z7525,(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3572⟩,⟨⟨Z366,Z5209,Z366,Z366⟩,⟨(R u84 Z1441 84),Z5803,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2512 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3859⟩,⟨⟨Z750,Z5425,Z750,Z750⟩,⟨Z1749,(R (R Z6867 u44 44) u108 108),Z1749,Z1749⟩,(R u63 Z2796 63),Z4322⟩,⟨⟨(R u29 Z1044 29),Z5555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1951,Z7148,Z1951,Z1951⟩,(R u122 Z3080 122),Z4535⟩⟩,⟨⟨⟨Z141,(R Z4822 u72 72),Z141,Z141⟩,⟨(R Z1331 u58 58),Z5708,(R Z1331 u58 58),(R Z1331 u58 58)⟩,⟨Z2235,Z7608,Z2235,Z2235⟩,Z3633⟩,⟨⟨Z459,Z5236,Z459,Z459⟩,⟨(R (R u29 Z1483 29) u61 61),Z5843,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2587 49),(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5455,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,(R (R Z6952 u44 44) u108 108),Z1811,Z1811⟩,(R u64 Z2857 64),Z4402⟩,⟨⟨(R Z1121 u54 54),Z5588,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2001,(R (R Z7250 u44 44) u108 108),Z2001,Z2001⟩,Z3319,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4631 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1191,(R Z5627 u103 103),Z1191,Z1191⟩,⟨Z2049,Z7351,Z2049,Z2049⟩,Z3463⟩,⟨⟨(R u78 Z291 78),(R Z4854 u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1391,Z5734,Z1391,Z1391⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R Z7690 u44 44) u108 108),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3707⟩,⟨⟨Z550,Z5265,Z550,Z550⟩,⟨(R u93 Z1581 93),(R (R Z6629 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2654 u20 20),(R Z4040 u72 72)⟩,⟨⟨(R u84 Z970 84),Z5496,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1848,(R (R Z7061 u44 44) u108 108),Z1848,Z1848⟩,(R u122 Z2975 122),Z4455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1215,Z5658,Z1215,Z1215⟩,⟨(R u109 Z2121 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3533⟩,⟨⟨(R Z347 u72 72),(R (R Z4880 u72 72) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,Z5775,Z1413,Z1413⟩,⟨(R u109 Z2412 109),Z7742,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3759⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5294,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6831,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2719 113),Z4233⟩,⟨⟨(R u84 Z1031 84),Z5532,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1905 109),Z7114,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3045,Z4516⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4799 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1261 29),(R Z5682 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R (R Z7539 u44 44) u108 108),Z2189,Z2189⟩,Z3589⟩,⟨⟨(R Z375 u16 16),Z5217,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 Z1450 84),Z5811,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2516 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3868⟩,⟨⟨(R u80 Z758 80),Z5434,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1762 u114 114),Z6889,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2817,Z4351⟩,⟨⟨(R u93 Z1082 93),(R Z5562 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u118 Z1960 118),(R (R Z7156 u44 44) u108 108),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u64 (R u63 Z3216 63) 64),Z4540⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4832 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u122 Z1349 122),Z5712,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2239 u108 108),Z7634,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3645⟩,⟨⟨Z495,Z5243,Z495,Z495⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5854,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2602 113),(R Z4012 u72 72)⟩,⟨⟨Z901,Z5459,Z901,Z901⟩,⟨Z1815,(R (R Z6975 u44 44) u108 108),Z1815,Z1815⟩,(R u118 Z2867 118),Z4408⟩,⟨⟨(R u118 Z1137 118),Z5595,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2031,(R (R Z7272 u44 44) u108 108),Z2031,Z2031⟩,Z3333,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4638 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,Z5634,Z1196,Z1196⟩,⟨Z2068,(R (R Z7370 u44 44) u108 108),Z2068,Z2068⟩,Z3488⟩,⟨⟨Z308,(R (R Z4860 u72 72) u103 103),Z308,Z308⟩,⟨Z1396,Z5743,Z1396,Z1396⟩,⟨Z2382,Z7703,Z2382,Z2382⟩,Z3713⟩,⟨⟨Z557,Z5274,Z557,Z557⟩,⟨(R u93 Z1593 93),Z6723,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2662,Z4202⟩,⟨⟨Z981,Z5510,Z981,Z981⟩,⟨Z1856,Z7083,Z1856,Z1856⟩,(R u126 (R u122 Z2985 122) 126),Z4474⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1226 u20 20),(R Z5664 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2136,(R (R Z7505 u44 44) u108 108),Z2136,Z2136⟩,Z3542⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4886 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1419 12),(R Z5791 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7750 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3764⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5300,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6841 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u126 (R u118 Z2769 118) 126),Z4238⟩,⟨⟨(R u84 Z1035 84),Z5536,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1924,(R (R Z7121 u44 44) u108 108),Z1924,Z1924⟩,Z3049,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4808 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z5689,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),Z7570,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3613⟩,⟨⟨Z406,Z5225,Z406,Z406⟩,⟨(R Z1462 u76 76),(R Z5823 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R (R u113 Z2521 113) u114 114),Z3882⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5443,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1773,Z6895,Z1773,Z1773⟩,(R (R Z2837 u103 103) u127 127),Z4358⟩,⟨⟨Z1096,Z5569,Z1096,Z1096⟩,⟨(R u118 Z1969 118),Z7202,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u64 (R u63 Z3271 63) 64),Z4554⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4838 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,Z5718,Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z7639,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3656⟩,⟨⟨(R Z509 u76 76),Z5249,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,Z6045,Z1553,Z1553⟩,(R u113 Z2612 113),(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u84 Z921 84),Z5469,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,(R (R Z6994 u44 44) u108 108),Z1821,Z1821⟩,(R u118 Z2878 118),Z4430⟩,⟨⟨Z1154,Z5602,Z1154,Z1154⟩,⟨Z2036,Z7309,Z2036,Z2036⟩,Z3375,(R Z4591 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23028 ok23028)
