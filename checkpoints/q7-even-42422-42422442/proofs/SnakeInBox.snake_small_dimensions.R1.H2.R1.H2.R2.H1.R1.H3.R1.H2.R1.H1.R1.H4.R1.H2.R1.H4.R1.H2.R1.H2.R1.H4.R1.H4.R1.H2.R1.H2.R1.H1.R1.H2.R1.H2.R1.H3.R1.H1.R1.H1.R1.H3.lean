import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24442 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1008893184392675358) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 1152998479547695112) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 7674737355146901635140) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 864786796906020910) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 98967723868206) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 747674507178983436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638012073)) (node (node (lf 1225023082331226124) (lf 783709903281045528) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 127553416003606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965)) (node (node (lf 7896026205551489900678) (lf 7527136358968959959068) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 5839167561) (lf 17181802604) (lf 5839167561) (lf 5839167561)) (lf 3457325))) (node (node (node (lf 1089541) (lf 878296495806578716) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 17180983304) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1990891)) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 1153003977508569102) (lf 7047028805) (lf 7047028805)) (lf 1957999)) (node (node (lf 86321931657363) (lf 7822320290746845429784) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 117661435084876) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223439) (lf 108862791794726) (lf 6510223439) (lf 6510223439)) (lf 140753462083774)) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719529) (lf 15973179502) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 1153049058962374692) (lf 761931) (lf 761931)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 783715955963707422) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 7084333445201925619756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 7305793433487435923464) (lf 680003) (lf 680003)) (lf 16443613413)) (node (node (lf 918820095354028164) (lf 1597518) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 882783596853985294) (lf 128107132035209) (lf 128107132035209)) (lf 17248936145)) (node (node (lf 6641530511650192507012) (lf 6715326497336932417564) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 738675560167014408) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 2097200) (lf 7852433477) (lf 7852433477)) (lf 3293449)) (node (node (lf 10478164980977407000588) (lf 7822194193255813709854) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 1044926383417786406) (lf 516147) (lf 516147)) (node (lf 999920077649821850) (lf 1098979471933243440) (lf 999920077649821850) (lf 999920077649821850)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 107213658636328) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 7527172396562072010796) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 1153003977374351372) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463)) (node (node (lf 95667109314694) (lf 6420178589958019465240) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664260774) (lf 116560447045686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 9932505108) (lf 44535388872717) (lf 44535388872717)) (lf 134705544077493)) (node (node (lf 87421443301511) (lf 7822194192156302082076) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 936833944040112140) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667591) (lf 114362497499206) (lf 7986667591) (lf 7986667591)) (lf 3359007)) (node (node (lf 105014031999119) (lf 7084369466302363254814) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1062957274601717828) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1108013059601662000) (lf 6510338135) (lf 6510338135)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 123155906297886) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 81372987424776) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 1153049061109858372) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261111941) (lf 107214061289518) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962452104) (lf 8264961095818015064110) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4899528773) (lf 828739301008605196) (lf 4899528773) (lf 4899528773)) (lf 16040943819)) (node (node (lf 82814444134824463330082835) (lf 7084360455804573614104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 140747555078166) (lf 61028331806735) (lf 61028331806735)) (lf 958569)) (node (node (lf 1677910037) (lf 7527172387765978988572) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542169) (lf 747682760227078164) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272537) (lf 135256305746036) (lf 6510272537) (lf 6510272537)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 900827138327379996) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 8265006128515753967656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187618913452080) (lf 6789149491433807593480) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1990819)) (node (node (lf 3020136461) (lf 109964249645128) (lf 3020136461) (lf 3020136461)) (node (lf 90671650296583557193433100) (lf 7527091336166825705524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416009) (lf 107761669537806) (lf 5436416009) (lf 5436416009)) (lf 1958123)) (node (node (lf 117108525670547) (lf 954846689524039704) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 14362001486) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 130853024677926) (lf 123709085556937) (lf 123709085556937)) (lf 17248821441)) (node (node (lf 101165338640520) (lf 6641584558137745408030) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 2097307) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 1044926379994775590) (lf 1007699) (lf 1007699)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 878301993499017246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 7084360466799689891884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (lf 16443547813)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 25841409253391) (lf 117659824472116) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 1098956382188994574) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17248886993)) (node (node (lf 7822230220957683957892) (lf 7822131141761518780444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 936833943771676680) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 127555697705016) (lf 134704470319301) (lf 134704470319301)) (lf 3408145)) (node (node (lf 103914386137229) (lf 7084333437505344225310) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 101163324604464) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1044942872669356080) (lf 6510321693) (lf 6510321693)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 57728186064937) (lf 7822338316140471222316) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 101164465455116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577847527)) (node (node (lf 1006739465) (lf 711652309242986520) (lf 1006739465) (lf 1006739465)) (node (lf 26941189365801) (lf 900825483825446976) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947084) (lf 134150351650836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1103514964915290292)) (node (node (lf 118207768879239) (lf 783712102304301084) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 1107970729880502284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 127557308317776) (lf 52232641372183) (lf 52232641372183)) (lf 3490079)) (node (node (lf 999903581552459926) (lf 8264961087021922041886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 1071965573368102982) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 140753998102576) (lf 6376054815) (lf 6376054815)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 864780748853870616) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 94569274638376) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9127198728) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1153056760107286632) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 819754099167117364) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1062926485121531916) (lf 57729796874311) (lf 57729796874311)) (lf 1639370194860933164)) (node (node (lf 12013723795) (lf 8264952076524132401176) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 114360215797796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1007731)) (node (node (lf 31337759285257) (lf 918820091125661724) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 1044920335634071572) (lf 3825639449) (lf 3825639449)) (node (lf 794709) (lf 6789149506826970382372) (lf 794709) (lf 794709)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 954848888547205148) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 918826688195428392) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 891787497708060680) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047258149)) (node (node (lf 95118293049483) (lf 954875276826345539) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 8265006135112823734324) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 130851414065166) (lf 128106595147973) (lf 128106595147973)) (lf 1958063)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 123159530176596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 13153894448) (lf 123159329734856) (lf 123159329734856)) (lf 3219847)) (node (node (lf 253979) (lf 7822176178857304195102) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 891802896575283236) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 1153052357631524902) (lf 1810635) (lf 1810635)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 7084369473998944649260) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1153049057083326472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167)) (node (node (lf 3154370575) (lf 15033720928) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 8265006136212335362102) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 1153029266276384782) (lf 5302231115) (lf 5302231115)) (lf 1990771)) (node (node (lf 47830836387863) (lf 6420223628153316507676) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 698139315498287116) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 135252279214136) (lf 134704470204565) (lf 134704470204565)) (lf 3162391)) (node (node (lf 990895282651873420) (lf 95668115193886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 127553751547952) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 140750776483888) (lf 15101305045) (lf 15101305045)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 1008900880974069804) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 127552744914956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781927)) (node (node (lf 5435940873) (lf 7084306412609045069848) (lf 5435940873) (lf 5435940873)) (node (lf 3288719401) (lf 918839882334961728) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 140747420860436) (lf 130306155323589) (lf 130306155323589)) (lf 16577880279)) (node (node (lf 118209782145171) (lf 7379508363183486566428) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 10403037198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 135253889826896) (lf 135804116066455) (lf 135804116066455)) (lf 3227941)) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 1108015261108060268) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 8560181064089500958776) (lf 15101321375) (lf 15101321375)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 13087473688) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 8264925063722461151272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 114358336749576) (lf 1564847) (lf 1564847)) (lf 1925351)) (node (node (lf 80396297311661228071944203) (lf 12215148598) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 8265060175009817395246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1153029266142167052) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029)) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 963882476215320652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412365) (lf 135250937036836) (lf 53331750412365) (lf 53331750412365)) (lf 17248936127)) (node (node (lf 84122774184073) (lf 954848888547295260) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 13288824902) (lf 3825541145) (lf 3825541145)) (node (lf 794649) (lf 1044925280483147812) (lf 794649) (lf 794649)) (lf 3473719))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 11274928168) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 1071931485487235080) (lf 140750441906360) (lf 140750441906360)) (lf 6778560549)) (node (node (lf 112710479093893) (lf 117653516173379) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 7822320306140008218676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 738668407435853838) (lf 128106595147913) (lf 128106595147913)) (lf 17248936173)) (node (node (lf 99516339626117) (lf 6198817663272125448220) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 129752774959212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 15838576688) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 1269907) (lf 7084324430306089467934) (lf 1269907) (lf 1269907)) (node (lf 864792845361676440) (lf 91269867372582) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826971) (lf 936849882931986480) (lf 1826971) (lf 1826971)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 864785691690139692) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7305550241306580729868) (lf 125908377215173) (lf 125908377215173)) (lf 7449927751)) (node (node (lf 96217938911371) (lf 6641530511643681980440) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 112162400469046) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 1153049057485979662) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577880243)) (node (node (lf 84023517546404981246148614) (lf 7084324429206577840156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 85221546786828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 127556503011396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440925)) (node (node (lf 10551960965571011592206) (lf 810734799580200990) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 1062950677531951160) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 1098992666072973360) (lf 14832803997) (lf 14832803997)) (lf 3318163))) (node (node (node (lf 4899151881) (lf 107213927071788) (lf 4899151881) (lf 4899151881)) (node (lf 101716168319113) (lf 123156845821996) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 17181016076) (lf 118210990497927) (lf 118210990497927)) (lf 15638257865)) (node (node (lf 5436219405) (lf 774702704026288152) (lf 5436219405) (lf 5436219405)) (node (lf 4362477613) (lf 1008911876090347584) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 9002839851673342902292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577650871)) (node (node (lf 6715326495144419672198) (lf 7084369465202851627036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 882790748645785614) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 135255500439656) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211559)) (node (node (lf 1466531) (lf 918821190637289502) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 630578717843881992) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 9076843020541638803512) (lf 1843297) (lf 1843297)) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 10603839518) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 78074452492296) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 8560181070686570725444) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261111943) (lf 900827139535339566) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 7084369475098456277038) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575395639430) (lf 7305658327697637818380) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1049465172316979368)) (node (node (lf 1225023082331226120) (lf 7822203197156533583896) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 134150485868566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974953)) (node (node (lf 7896026205551422750854) (lf 864776895597117468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 1071941932995690510) (lf 3825655849) (lf 3825655849)) (node (lf 712789) (lf 134156391448686) (lf 712789) (lf 712789)) (lf 3359023))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 6789140484234552836104) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925315)) (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 117659421818926) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 91268994875406) (lf 4899512329) (lf 4899512329)) (lf 1648378493627318350)) (node (node (lf 99516071190675) (lf 7896107267041817853976) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 123158993305676) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 114360350015526) (lf 5436448841) (lf 5436448841)) (lf 135255903944894)) (node (node (lf 84122707067016) (lf 117658213859356) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719513) (lf 16509747227) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1153055656032239652) (lf 1007709) (lf 1007709)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 783713201077731358) (lf 11074183301) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 7527055302971760164908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (lf 15906676933)) (node (node (lf 918828891447050372) (lf 963886881576763476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1008905279020580916) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 891790796242944014) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17248919785)) (node (node (lf 7822122132367603810436) (lf 7084261378811794538524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 85221278351368) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704818709) (lf 107764488110136) (lf 5704818709) (lf 5704818709)) (lf 3326217)) (node (node (lf 10478164998020038606868) (lf 8264916051025648255006) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 1062940781927301158) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1107986671322202160) (lf 1810525) (lf 1810525)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 900814488709169196) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 90169349013516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375)) (node (node (lf 95668115988618) (lf 6641539518842936737816) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071952929991475342) (lf 117659958689846) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 101165002326036) (lf 59928820162573) (lf 59928820162573)) (lf 134706416615636)) (node (node (lf 100615985504407) (lf 8264916049926136627228) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 1044920335097200652) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839052823) (lf 127556637229126) (lf 5839052823) (lf 5839052823)) (lf 3408159)) (node (node (lf 122606218043535) (lf 7527091324072197799966) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575925) (lf 140750642962500) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 140753058463792) (lf 6510338127) (lf 6510338127)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 6420241649148895789096) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 6789068426640514777096) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 8560226107782356140102) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110512261243017) (lf 1008901984982138926) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 882782497342357516) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 7379508360984463310872) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 963880277192065096) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 91270471270436) (lf 61028197556295) (lf 61028197556295)) (lf 7852597305)) (node (node (lf 31337759301641) (lf 900805692616146972) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543157) (lf 85222083657748) (lf 4362543157) (lf 4362543157)) (node (lf 712777) (lf 17181868148) (lf 712777) (lf 712777)) (lf 3506479))) (node (node (node (lf 2483134469) (lf 918823944650850332) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 105564391079976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 1153012773199069192) (lf 141300197744825) (lf 141300197744825)) (lf 8929278100447367282850)) (node (node (lf 5167620109) (lf 963880277192015939) (lf 5167620109) (lf 5167620109)) (node (lf 90673421238059478307651596) (lf 8264961099116549947444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 108861181181966) (lf 57729796874249) (lf 57729796874249)) (lf 16040943791)) (node (node (lf 117110136283283) (lf 10201186328) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 15033172046) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 135251071254566) (lf 14027432137) (lf 14027432137)) (lf 17248821441)) (node (node (lf 101165338624136) (lf 6715371534432717832222) (lf 101165338624136) (lf 101165338624136)) (node (lf 101716973658265) (lf 747687708499165220) (lf 101716973658265) (lf 101716973658265)) (node (lf 104576584825608356753915930) (lf 140748628820006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473729))) (node (node (node (lf 1105927) (lf 900827138461597726) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 7527082324569524437036) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 8560181037701221892104) (lf 1613893) (lf 1613893)) (lf 15369543845)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 123157382692916) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747592) (lf 140747018207246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140753462198504)) (node (node (lf 7822230220957885309060) (lf 8264852999531353325596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 1044920334828765192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 129754720993336) (lf 117112149942421) (lf 117112149942421)) (lf 3457297)) (node (node (lf 846763051944411276) (lf 7527055295275178770462) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 107762541953072) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1098986069003108400) (lf 6241820749) (lf 6241820749)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 810742495423397932) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 107761535320076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047)) (node (node (lf 3288457229) (lf 7822131139562495524888) (lf 3288457229) (lf 3288457229)) (node (lf 35737416622125) (lf 7822320312737077985344) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 135249863294996) (lf 114912724082829) (lf 114912724082829)) (lf 134705476960436)) (node (node (lf 118209782161559) (lf 8264925057125391384604) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 140747891376140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 129756331606096) (lf 135804116164807) (lf 135804116164807)) (lf 3522847)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 1071971070926241872) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 7305793459875714990136) (lf 6375989279) (lf 6375989279)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 6715398561528040243240) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 101164197019656) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1153056760912593012) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 12080930868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 105564793733166) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 140746883989516) (lf 44535120453641) (lf 44535120453641)) (lf 13429720636300764741676)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 117661166649416) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 127554355527716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007723)) (node (node (lf 1677893641) (lf 7822338307344378200092) (lf 1677893641) (lf 1677893641)) (node (lf 35737953443865) (lf 11007123492) (lf 35737953443865) (lf 35737953443865)) (node (lf 5704851481) (lf 8560036937906308562980) (lf 5704851481) (lf 5704851481)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 963856087936163868) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 8265060171711282511912) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 936823494652854280) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637)) (node (node (lf 112710479093899) (lf 13691543628) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 134149948997646) (lf 110514274869385) (lf 110514274869385)) (lf 16040943791)) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 13288128560) (lf 5839167571) (lf 5839167571)) (lf 3293443)) (node (node (lf 221203) (lf 8264898036627138740254) (lf 221203) (lf 221203)) (node (lf 864792845495992472) (lf 1044925283906158628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1153055656166457382) (lf 1810587) (lf 1810587)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 1008895937332641822) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 7822239236948668891180) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 78074720927756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274567)) (node (node (lf 5301854223) (lf 15033172035) (lf 5301854223) (lf 5301854223)) (node (lf 91277957880799342247591950) (lf 105565330604086) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302214667) (lf 8560181040999756775438) (lf 5302214667) (lf 5302214667)) (lf 16577896691)) (node (node (lf 47832447000599) (lf 7822176177757792567324) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 10403020812) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 17181376568) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408153)) (node (node (lf 8117414155484147122316) (lf 6715425577628246376478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 129752774836272) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1044949469739221040) (lf 15101305037) (lf 15101305037)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 918828892922937388) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 11543363628) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 129751768203276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15503777959)) (node (node (lf 5436219407) (lf 8264898033328603856920) (lf 5436219407) (lf 5436219407)) (node (lf 4362477615) (lf 8265060184905422045248) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 7231952420594004721684) (lf 114912724033677) (lf 114912724033677)) (lf 16577880247)) (node (node (lf 100615985488007) (lf 810733700068573212) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 738675560569667598) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 17181573200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309861)) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 140753327317100) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 8781541992974418231352) (lf 1827031) (lf 1827031)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 711654507528044572) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 95668786282536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564831) (lf 127552476479496) (lf 1564831) (lf 1564831)) (lf 1990887)) (node (node (lf 9597722763) (lf 13087719478) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 954858784151945262) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 1153030365653811212) (lf 5436416069) (lf 5436416069)) (lf 15906676941)) (node (node (lf 46731190542357) (lf 7822284261949826400280) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 13690847308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 17181212708) (lf 5436465229) (lf 5436465229)) (lf 140753999085790)) (node (node (lf 101715094462613) (lf 1008892084881047580) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 13959913552) (lf 106115288719541) (lf 106115288719541)) (node (lf 598041) (lf 140748494602276) (lf 598041) (lf 598041)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 878294296917508126) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 1098953083654111240) (lf 565315) (lf 565315)) (lf 16443580645)) (node (node (lf 112711552835717) (lf 123156241842254) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 8265042163909842763828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035269) (lf 747675606690611214) (lf 128107132035269) (lf 128107132035269)) (lf 16040960209)) (node (node (lf 117108525670533) (lf 6346391615862070296604) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 698134917183275016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 15972810800) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 1269899) (lf 7379472335485979164702) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 882796796832153638) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1044936275599491120) (lf 1728715) (lf 1728715)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 774711505823563816) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061861) (lf 7822284272944942678060) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 8707502790911056789516) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719)) (node (node (lf 96217938911367) (lf 7379400274593406222360) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971431) (lf 954863182198456374) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1153052356020912142) (lf 1679437) (lf 1679437)) (lf 2007157)) (node (node (lf 87421443301523) (lf 7379472334386467536924) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 828747552983023628) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 134153572876356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693)) (node (node (lf 10551960982613777399830) (lf 7822230222052832739358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 891820488761327684) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1107999865461932080) (lf 14832738461) (lf 14832738461)) (lf 3375457))) (node (node (node (lf 4899282953) (lf 11544059948) (lf 4899282953) (lf 4899282953)) (node (lf 128105521160357) (lf 7084360467899201519662) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 738667307924226060) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241481)) (node (node (lf 5436219401) (lf 7822194189957278826520) (lf 5436219401) (lf 5436219401)) (node (lf 4362477609) (lf 12885540928) (lf 4362477609) (lf 4362477609)) (node (lf 8117504253868195217548) (lf 10066722838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805189939383)) (node (node (lf 7895918115861830975622) (lf 7527091322972686172188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 891797947900542990) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 17181769832) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309863)) (node (node (lf 1351717) (lf 8265060166213724373022) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 7231754255613330292744) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 9003083065844430651448) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309935))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 116558836432926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 639585917098639368) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 1153030369411907652) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 92919001325701) (lf 918841538044854318) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 7527091332868290822190) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 8707610877302113878028) (lf 1646665) (lf 1646665)) (lf 7449976939)) (node (node (lf 1225023082331209736) (lf 95667712540696) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16308936883) (lf 918844280381472840) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 135249997512726) (lf 61028331806791) (lf 61028331806791)) (lf 7986815033)) (node (node (lf 1253401) (lf 8265006121918684200988) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 140747891392526) (lf 3825655833) (lf 3825655833)) (node (lf 6510272585) (lf 135255903092846) (lf 6510272585) (lf 6510272585)) (lf 3408175))) (node (node (node (lf 1409359877) (lf 864780749122306076) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 7896026211044618059816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 1153011673687425032) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925283)) (node (node (lf 7453250302387237781643) (lf 918844288233209928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 123156980039726) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 9529851918) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493627318318)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859493557) (lf 14227767374) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 127554489745446) (lf 6510223437) (lf 6510223437)) (lf 2105569)) (node (node (lf 101165338640532) (lf 123155772080156) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107875993) (lf 16510050422) (lf 101717107875993) (lf 101717107875993)) (node (lf 778315) (lf 828753594659766310) (lf 778315) (lf 778315)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 878297595452440606) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8264925065921484406828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 8560172030501967134728) (lf 1630403) (lf 1630403)) (lf 15906676901)) (node (node (lf 918828892453707914) (lf 14228414548) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060967) (lf 12080234548) (lf 61026184060967) (lf 61026184060967)) (node (lf 936859236700815496) (lf 936826793187737614) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906709713)) (node (node (lf 7822230220957885309074) (lf 7526983236581629083676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 882790748243132424) (lf 34638307581975) (lf 34638307581975)) (node (lf 7852433429) (lf 108863999754296) (lf 7852433429) (lf 7852433429)) (lf 3457291)) (node (node (lf 10478164998020038606860) (lf 94568603549726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007679) (lf 1071947981182058534) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 140749836845104) (lf 6510321749) (lf 6510321749)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 91268860657676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863)) (node (node (lf 95668115988614) (lf 7379409281792660979736) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176664260750) (lf 123157516910646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 107762072190996) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615604)) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 1062934733606715404) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 135253218738246) (lf 7986667543) (lf 7986667543)) (lf 3440927)) (node (node (lf 855771350710796430) (lf 819741998834958366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 936857584546742342) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 140753461166128) (lf 6510338079) (lf 6510338079)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 702645109250031640) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 7084324435803647606824) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 82472499068936) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9076897090125446414440) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756688309476966532) (lf 11678277678) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154485291) (lf 7379562416274619760686) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 936825693676109836) (lf 40136939708425) (lf 40136939708425)) (lf 1941613)) (node (node (lf 12013707411) (lf 7527082313574408159256) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 13422411848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 11006246948) (lf 61029271330887) (lf 61029271330887)) (lf 958521)) (node (node (lf 1677910025) (lf 7822320292945868685340) (lf 1677910025) (lf 1677910025)) (node (lf 31339638497305) (lf 882790749048438804) (lf 31339638497305) (lf 31339638497305)) (node (lf 5839069209) (lf 17181884534) (lf 5839069209) (lf 5839069209)) (lf 3522863))) (node (node (node (lf 4630618117) (lf 918841536836894748) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 7822320299542938452008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 828737101985349640) (lf 141300197728441) (lf 141300197728441)) (lf 7315726437)) (node (node (lf 5167751181) (lf 13423108168) (lf 5167751181) (lf 5167751181)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028745) (lf 114358739402766) (lf 7047028745) (lf 7047028745)) (lf 1958119)) (node (node (lf 86321931657349) (lf 7896161310237346398232) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460757) (lf 8265105231896812109908) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206733) (lf 17181229094) (lf 15101206733) (lf 15101206733)) (lf 3187075)) (node (node (lf 1269787) (lf 7084306415907579953182) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 90170355744804) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 8560118003799113007142) (lf 1827037) (lf 1827037)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 89620801503262) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 810742496161595436) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 1153030365385375752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074085041038983332)) (node (node (lf 3154239499) (lf 14362001475) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 864791189248278582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 7305793436785970806798) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 130857723298000)) (node (node (lf 1237015) (lf 86871887822876) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1062934733338279944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 130854232637496) (lf 134705007206597) (lf 134705007206597)) (lf 3490065)) (node (node (lf 990878240020267148) (lf 7822203200455068467230) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 108862053597232) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 140750642249776) (lf 6241820701) (lf 6241820701)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 112161729380396) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 108861046964236) (lf 1630279) (lf 1630279)) (lf 16040911015)) (node (node (lf 5435940877) (lf 86871619387416) (lf 5435940877) (lf 5435940877)) (node (lf 3288719405) (lf 8265042170506912530496) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 17181081620) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 100615985488019) (lf 95667980976156) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 698139315632504846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 130855843250256) (lf 118211661586583) (lf 118211661586583)) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 864777995108745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 1062977065811017832) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 9002893914660080746552) (lf 15101321431) (lf 15101321431)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7084333443002902364200) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 107761266884616) (lf 1564855) (lf 1564855)) (lf 1876163)) (node (node (lf 900812294652502150) (lf 12080144436) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745452171) (lf 109962840309806) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 9002839847275296391180) (lf 7047028807) (lf 7047028807)) (lf 15906726093)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 123158724870216) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 129753378816036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17249001711)) (node (node (lf 3825410069) (lf 8265060165114212745244) (lf 3825410069) (lf 3825410069)) (node (lf 4362543145) (lf 1269808) (lf 4362543145) (lf 4362543145)) (node (lf 696345) (lf 1153012775078117412) (lf 696345) (lf 696345)) (lf 3408183))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 954855485617061928) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 1044909887320358920) (lf 140750441922748) (lf 140750441922748)) (lf 7315693605)) (node (node (lf 112711552835723) (lf 13690830915) (lf 112711552835723) (lf 112711552835723)) (node (lf 846771849111306380) (lf 7527172400960118521908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 135249460641806) (lf 128107132035271) (lf 128107132035271)) (lf 16040911023)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 85221681618958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 13959299120) (lf 14430150867) (lf 14430150867)) (lf 3350935)) (node (node (lf 1286299) (lf 92369580261406) (lf 1286299) (lf 1286299)) (node (lf 833265998702641304) (lf 1062939682415673380) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 882806686598234160) (lf 1827027) (lf 1827027)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (node (lf 57727649128487) (lf 100067101294636) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 6051171644292049518604) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535)) (node (node (lf 5301985295) (lf 15033983072) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 109963377180726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1153030365788028942) (lf 15772262603) (lf 15772262603)) (lf 16443662515)) (node (node (lf 47832446984211) (lf 8264898035527627112476) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 738675560435449868) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 108864805060676) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375389)) (node (node (lf 1302559) (lf 7379508364282998194206) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 130852286480432) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1062963868517138480) (lf 15101304989) (lf 15101304989)) (lf 3473755))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 116559775957036) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821735768159698950) (lf 134149814779916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1908841)) (node (node (lf 3288440841) (lf 92369177608216) (lf 3288440841) (lf 3288440841)) (node (lf 35737416605737) (lf 112163071557696) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 7305739396888977145876) (lf 130306155323533) (lf 130306155323533)) (lf 16577781975)) (node (node (lf 118208171532423) (lf 8264952078723155656732) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 747682759824424974) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 130857453863016) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326245)) (node (node (lf 1368227) (lf 900806792127774750) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 5460866824533992112136) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 9002902921859335503928) (lf 14967038111) (lf 14967038111)) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 878294296783290396) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 7379508369780556333096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 134149546344456) (lf 1581121) (lf 1581121)) (lf 1892547)) (node (node (lf 11476770955) (lf 918839888039215168) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 1008901980485697582) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1153049057351761932) (lf 57729796874309) (lf 57729796874309)) (lf 15906676909)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 8265096220299510841420) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 11140464678) (lf 53331750412361) (lf 53331750412361)) (lf 140753999085758)) (node (node (lf 101715094462601) (lf 10469621788) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 15570526312) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792315561036808216) (lf 8560118002699601379364) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 774708756708950046) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 140746615554056) (lf 581699) (lf 581699)) (lf 15638241477)) (node (node (lf 112711552966797) (lf 1335374) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 1153012773601722382) (lf 114912455598217) (lf 114912455598217)) (lf 17248936169)) (node (node (lf 117110136348821) (lf 6420178592157042720796) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 698139315229851656) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 16375513136) (lf 16309182611) (lf 16309182611)) (lf 3178761)) (node (node (lf 1286173) (lf 7527046288075924013086) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 891803996086911014) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1062950674377408560) (lf 1728667) (lf 1728667)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 878296496611885096) (lf 4764917767) (lf 4764917767)) (node (lf 26940786647049) (lf 8265006130714777223212) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 1152999579327774732) (lf 125907571875973) (lf 125907571875973)) (lf 7986798663)) (node (node (lf 783713206178758790) (lf 8264843990133075312664) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 1008906378532208694) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1153055654555844622) (lf 42336231399437) (lf 42336231399437)) (lf 7852433461)) (node (node (lf 100615582834835) (lf 7527046286976412385308) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 882790748511567884) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 135253084520516) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 10551960982613777399822) (lf 8264952079822667284510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 936856485035114564) (lf 1400987) (lf 1400987)) (node (lf 1008927826794610844) (lf 140751447654448) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408225))) (node (node (node (lf 79791760605869319544422404) (lf 13087637548) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 7379508373079091216430) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 8707601870102859120652) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638241449)) (node (node (lf 1225005487863463944) (lf 94568200896536) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 101165136543766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1112522164304265398)) (node (node (lf 7896026205551489900690) (lf 7822239228152575868956) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558569) (lf 936833944174329870) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 134156257230956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 29140078370853) (lf 112160789856286) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 7305541231908302716936) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 9076897063737167347768) (lf 141302345490641) (lf 141302345490641)) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 117658348077086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 1152999579059339272) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 8560226106682844512324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 95668451000366) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962468488) (lf 819750794927980590) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453701) (lf 1153012773467504652) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235)) (node (node (lf 1543675923) (lf 6715425574329711493144) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7822338331533634011208) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 17181098006) (lf 44535523106831) (lf 44535523106831)) (lf 974905)) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 738675560972320788) (lf 35737953542185) (lf 35737953542185)) (node (lf 794711) (lf 17181818990) (lf 794711) (lf 794711)) (lf 3440943))) (node (node (node (lf 2483101701) (lf 900805692213452828) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047669808) (lf 747672308155727880) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990851)) (node (node (lf 1155085) (lf 109956397858883) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 7084369478396991160372) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 101164599672846) (lf 7047094345) (lf 7047094345)) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 112160387203096) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 1008923970718318670) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 129753513033766) (lf 6510223433) (lf 6510223433)) (lf 2105537)) (node (node (lf 828746454143238280) (lf 6420223629252828135454) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 16509788278) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007711) (lf 936839987327270950) (lf 1007711) (lf 1007711)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 1153029265873731592) (lf 1663171) (lf 1663171)) (lf 16443547845)) (node (node (lf 7527046286980775231620) (lf 14227767363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 8265096207105371308084) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 1044913185855242254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248919761)) (node (node (lf 7822230218758660702340) (lf 711654508266242076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 891797947497889800) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 114361557975096) (lf 64327135043605) (lf 64327135043605)) (lf 3375377)) (node (node (lf 85837127663780156267462668) (lf 6715398556030482104350) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 101158828245019) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 936856480001851440) (lf 6510321741) (lf 6510321741)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 878297596391964716) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 918828887218683948) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 9395634188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831)) (node (node (lf 783713206178758790) (lf 7526983234382605828120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 7527172407557188288576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344237589254090412032012) (lf 108861583835156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134706416484532)) (node (node (lf 100615582834823) (lf 7527055294175667142684) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 1071941932861472780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 17181491270) (lf 47834326425623) (lf 47834326425623)) (lf 3473695)) (node (node (lf 999886538786652302) (lf 7822239229252087496734) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 1062958374113345606) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 140753863868464) (lf 6376054863) (lf 6376054863)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 810737553325326360) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 8264916056523206393896) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581247) (lf 91268592222216) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1153055660595642472) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 13087653934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 864786791201767470) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 1044912086343614476) (lf 5436416071) (lf 5436416071)) (lf 1639370194860933196)) (node (node (lf 14161191059) (lf 810731501045317656) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 7896161336625625464904) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 101166076067876) (lf 61028197523471) (lf 61028197523471)) (lf 860217)) (node (node (lf 3825410071) (lf 109961632350236) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 891797948303196180) (lf 3825639465) (lf 3825639465)) (node (lf 712729) (lf 747687701318516772) (lf 712729) (lf 712729)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 85767142006812) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7896107275837910876200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 882780298319101960) (lf 106115624304824) (lf 106115624304824)) (lf 7047258181)) (node (node (lf 42334217805837) (lf 13422362691) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 864790089736650804) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 127552879132686) (lf 114912455614661) (lf 114912455614661)) (lf 16040911023)) (node (node (lf 99516339658901) (lf 8265096191712208519192) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 117661971955796) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 12348489776) (lf 15101206729) (lf 15101206729)) (lf 3195139)) (node (node (lf 237595) (lf 7379454321087469649950) (lf 237595) (lf 237595)) (node (lf 7084382990303170461848) (lf 882795697320525860) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810643) (lf 1153049059096592422) (lf 1810643) (lf 1810643)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 107212987547678) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 98967589650476) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 8560226073697495678984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455)) (node (node (lf 3154239495) (lf 14362894422) (lf 3154239495) (lf 3154239495)) (node (lf 91276186993368266130636814) (lf 7822284278442500816950) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 8560172033800502018062) (lf 1663051) (lf 1663051)) (lf 140753327947984)) (node (node (lf 30238650343447) (lf 6346436651858344083484) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 698136016963354636) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 134152767569976) (lf 121510330671253) (lf 121510330671253)) (lf 3358995)) (node (node (lf 990895282651873428) (lf 8264925058224903012382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 114359611818032) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 936857579513495600) (lf 6241755165) (lf 6241755165)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 900814488306286627) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 954857684640317484) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 114358605185036) (lf 47834058006599) (lf 47834058006599)) (lf 16577781959)) (node (node (lf 3288457225) (lf 6715371531134182948888) (lf 3288457225) (lf 3288457225)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510062301381) (lf 7305649324896429572116) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575)) (node (node (lf 118208171532435) (lf 7084360458003596869660) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 698140415144149006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 134154378182736) (lf 135804653068487) (lf 135804653068487)) (lf 3195173)) (node (node (lf 303139) (lf 7822284265248361283614) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 1071986464089030764) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 9076680890955053170744) (lf 1843423) (lf 1843423)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 10201096216) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 783718699374067752) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 108860778528776) (lf 12819226783) (lf 12819226783)) (lf 1876131)) (node (node (lf 900812294652502148) (lf 13087703092) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15772016811) (lf 918829986730311726) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 8707745985290935238668) (lf 4899528713) (lf 4899528713)) (lf 15906726061)) (node (node (lf 29139004465171) (lf 8264961083723387158552) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 954875276826361932) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 134151425392676) (lf 1712209) (lf 1712209)) (lf 17249001663)) (node (node (lf 10330428896601853558792) (lf 112160655638556) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 13154607172) (lf 4362543129) (lf 4362543129)) (node (lf 794697) (lf 828752495148138532) (lf 794697) (lf 794697)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 1008898681950814248) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922744) (lf 1062924286098276360) (lf 140750441922744) (lf 140750441922744)) (lf 7852564549)) (node (node (lf 95118293049477) (lf 13691805772) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 900818886755680308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 17181032462) (lf 114912455614601) (lf 114912455614601)) (lf 16040960233)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 10402881584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 15570108464) (lf 16309199059) (lf 16309199059)) (lf 3482023)) (node (node (lf 1302683) (lf 6420241643651337650206) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 1098968479434702884) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 891813885987192880) (lf 1827019) (lf 1827019)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 10603749406) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 7527136367765052981292) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 639588116121894924) (lf 112713432342661) (lf 112713432342661)) (lf 7986864231)) (node (node (lf 43433863667727) (lf 6346382606463792283672) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 918834384776822838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 9002947934765865107470) (lf 13758980235) (lf 13758980235)) (lf 16577880275)) (node (node (lf 47832447049751) (lf 92369446043676) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 747682759690207244) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 114362363281476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3391773)) (node (node (lf 10551816850382935736334) (lf 7527082316872943042590) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 17181138992) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1071971067906097200) (lf 14832804045) (lf 14832804045)) (lf 3539291))) (node (node (node (lf 2751668233) (lf 94568939372588) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402121) (lf 117659287601196) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 135249326424076) (lf 127008023060679) (lf 127008023060679)) (lf 13282128667113555558440)) (node (node (lf 5435924489) (lf 6641602569237720039448) (lf 5435924489) (lf 5435924489)) (node (lf 3288703017) (lf 954868679756595264) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 8560117993903508357140) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813353) (lf 85221681004558) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 134155988795496) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 76974940848136) (lf 12685058205) (lf 12685058205)) (node (lf 1826975) (lf 9003056044246666379320) (lf 1826975) (lf 1826975)) (lf 3162479)))) (node (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 8264952085320225423400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 135249057988616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1892515)) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 11677581358) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 1153051256375050252) (lf 44535120437257) (lf 44535120437257)) (lf 15906480301)) (node (node (lf 46732801187861) (lf 900803493592891416) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 116561923440716) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 101166210285606) (lf 5436465225) (lf 5436465225)) (lf 140753998954686)) (node (node (lf 101715094446217) (lf 8265096193911231774748) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 15838961772) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 9002839860469435924516) (lf 778333) (lf 778333)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 878296495940796446) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 9002839845076273135624) (lf 614467) (lf 614467)) (lf 15638241445)) (node (node (lf 774704907278172292) (lf 639043) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 8265060178308352278580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 828740400520232974) (lf 128106595131529) (lf 128106595131529)) (lf 16040927441)) (node (node (lf 117110136283269) (lf 6641539521041959993372) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 10402988040) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 16509747248) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 10478020865789331144716) (lf 774706002561171486) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 936839992360697894) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1071957873766367280) (lf 1663131) (lf 1663131)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 878297596123529256) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128485) (lf 105564659515436) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 1153002877862707212) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663)) (node (node (lf 86871016292486) (lf 85772107743256) (lf 86871016292486) (lf 86871016292486)) (node (lf 855780147877691534) (lf 12214452278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 82473304375316) (lf 59928820162629) (lf 59928820162629)) (lf 134706483601589)) (node (node (lf 118207768879251) (lf 774704903049543708) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 891797947766325260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 17181474884) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 86441664369572064459407374) (lf 98966650126366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 1044942876092203076) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 1099005860212703280) (lf 1826911) (lf 1826911)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 810743601377476654) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 8264952088618760306734) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035937878814244998) (lf 1153011673955860492) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108474212521)) (node (node (lf 1225023080049508360) (lf 7379481339386699038744) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 108861718052886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913385)) (node (node (lf 7896026202252887867526) (lf 100066027552796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1044920335231418382) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272597) (lf 135255768875116) (lf 6510272597) (lf 6510272597)) (lf 3391789)) (node (node (lf 29140078338053) (lf 954849988058923038) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 8559919828922833928200) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 1153055657374416952) (lf 141302345474257) (lf 141302345474257)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p24442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x722083c0310a86041c22881590f6620143a84f5d86ba05fa7adc34104593d4e22180411ea53d66191831f07bd3d5e34286929eab0b040704f399e721f027a9c4f708cd1b562b585c086c71b541ef435f86be0d8c1ef424383ea090a7a8c6650962072631e8682813b02740e483de9e9f10641ef4f4d86b6090a7a5c43b00521142760c19b1d813bae3ab87628f6b3bac3da457b805215ea7a4c1f10cbe08b2764c6671d913d1e35e8f45883617dc38f4f43858608aa7a0c2c101cd197621e865d0ac211ca79fc7e90ced3cf620d87ef8bee07a23a1c7430f461fbc33b4f3b9cfa1ef279cc7d90ef53cde68987e89e6b0b14115457b887618dc2a084508af315e42da857a9e6701cc74e4f298a6a15da71ec54308a11d062218e3c868f0d1c794436f8fb21d021b6c36d07a60dba798c0351e053cbe31d86829e5b1b8c18286e69e5307c47944f2b800e000c0bc4f298caa016c116447b888a11ea19dc06d08fd0cde19d83cd066d3c9e2e88f258bda180a791c1650bea15da790c1310bb2155a78fcab303030f8c1f28a4e82fb0604007817c862f362c68d831719d93c760f9803f04313c6e78d8ce3031e337a78dc195031233f2375c10b02811b9e37586130dcd391600a80b31c891e063ff87809e331b7457f4f17851a0b5278ac64b04413c4e2a585c09e23026c05f4f0f8da61b921abc6d30c8e1b920f5c3d1079617c40f5435186ae0d441ef42458826105c1224f0d88220d9a785c629003d3c263928608840b07bc01582a704093c1e04d80e09e0b026c06e4f038136030a77dc727086904a60948efa9e0319c41224eff88163a4277ec0e10522026c15e460b87e2103c21a46098c1616b4304479790061e5a77dc5d9085107460da81d09df3026c0604de1837606d40604dd38136037a37fc6ff1ba5370e6e18de09def07dc148801e9deb38bc1d681409de7197c238c43d08e137f6384870f1bf93bc621e805f08e53bbe18083de9ddb07d4336862a8edf1dbc775c8070e7d3ba633b822b1dcf1ddc3f447bb8f76201439e4ee5801e005406f4ddb851e0b7a37fcdd90dfe376a771c3ff0841113e21d844e9dc31db4689c8050f75342e7708d0b1a4a09246894d0b84be09546854ee19a1a34dc1278d1c9dbf07bc1024edd887618bc24e844e9db73b6c07c80eb19593b6e62980f318dd03262fb841b0e4103160628005019138fe2098e3e9db317cc37c871e9daf06c4202814f03b53b560d8840701ae0772769c5fb084a1f7c3f087ac83d306dc0f444398bde1ca40a5c40f0e4105160a28007029510de0f980390c920ca413c821e812f10e41e58436812b025c00180949da3011423247318a76007400785770aea19bc23f472f80021cc43974ecf8d121362241c071088a15c433784829bc336ec3838de09b871c3c3818dc29d9b10643914ecb8c7a118a764c1f506b209d4121404b80a603d40258d328a9b18c4102404b81ea013c67d80f501ee34d407a80510096153275ec70f194d15362228d1d0ce63af22a4c5490a9a1702763c30907bd3b162eb84fe9d8701140a34ec1821605fa75fc4af1d553af675784831a6e15c43818d3e9d77110c0f98047003d3ae629a85c09d6f12c475647f78fd220143fb4b839706170275aceb10fd53ace325804708cd1ede3ec87b69d63201c3b74eaf896a3ab63328eaa8eeb010c19781468e6b1cd43ba40a58376029223ec44508f93aae222847e9d5319ac753c67305c13a762228e9c8ed739c45bb473b8ed617ec39d87e29d2f17942f58a708ec33a5c3b04ea58a223a8e39b87669d4309143368e9f8ce21c8a74ec67308fd3a6e0fa82448a5314a43014e278baa389a74cc3f9039d1f262f185c90a2217ec3e48e9790161f6a74ac13b0252007a749c125026a007a748c28f05c9073e2ec81ce9d1f175c2aa4e8d888a120a745c1f50ce60912744c72716053a1e29a855a9cf706d473d4e858e4a2c8a741c80b0f911fce40087f29d031b4c3714e7f8d3e29e273ec8070f691f363ab87dc8e6f1cdc3e6477f90121dfa73dc3f303a139e63db87d90ee539de1f88e608fa31ed440387d09c53176c7144e758f22200c3ac4e738f6a201c3f54e71836e06ec06f4e6f851e0b82736c7090e1a3522735cd4f0e1e35da734c3f1085d399e1d48e2c9ccb02e40e84e6383ee07e41ef4e61851e0aea72fc3cf05c1390e1fe8e429cbb1cdc3a581009cb71e9c3abc8090ead1d363d681010e731ce43a64e59876634ba72bc20907ea0ad272ac0db03d51e3e404878e9ca7111c22485c09ca313ac2e04e4f863a392a726c3011c970a3c1fa83de9c930fdc723c12f085139160e881cd07ee051a721c2ff0699390609b81aa9c7f06dc0b181e89c7b191c23447e58eda1dde402877681cb034465240e381c6003407247af8e761eba3c6c73b0f191cb639687e50c191e263ff87888f07202c3c14e3b8216007a71cc1b703d538de29a85569c6b018406f4e338f4a38c640587608ed31f843b44e2f874e38b61f7842e9c570fd415b4e29836a02f4713c3f903a11d761ff83e7035e0bac21280a90f5a071439c875c9c4b06bc05481c51c470404710c75710121d2270fc5e30bf5073e0da8131039d10a60da81ce884f10a41dd84269c3b06bc2e483e70385386e0d885e50802076a70cc4d509f1385e1bf83fd084d385634583dd0b81) (q (ReplayFast.packedGroup 6 0x406e318802a9d9f027c76750198f4e108a80bc02900f9405631886511f9200aa7b6c6311ed9404e25787e08f3b18bc3ce4f7f8ca214147bf50118c7a12ec3f0500f808e3f6a3a0c0450e811f8602087e08f3b114422785cb0a6613a627487a10f393f6e1388fda9e6b196c79a500d84f618fc805c327043d40260388eaca00f18e422744b58cca12d2802c4d50d15400e180836aa003199419d4fdf8a863f7a7ffc63f0d0512d625a833a9ffb19cc1204ffb892219da7e3cfc7089d3fe6030809b1ea900ae01582a11dbd081e0188313040d3fde324821e9feb16b42bb4ff387ea39827f8c15f02253fbe031819d01253fb613e803900ca3f6a7f5c63f04393fa63398f8e9fcf00cc31c8fe506261ee439a82069fcb150c2284fc79cfa3f1a7f1c25f09423f7a7f0c6551f793f7e31c8edf1cf211427eecfc90a993f6e333863f1fb3090c120821f1c9a08727ebc64b043d3f561ea82ba9fa700ec25e80909fa3192c10e4fcf80c606740464fcd807208627e5c6311f933ac47e3c7eb0ced3f1603384b901213f0e0338f609f8300ec25f8090944b0dcc1b6834114493efe09783f70bb610a27dec0330c6219dc3f58e7d1d62113c76f84db05363cc23d1c03308a2081c29f87a29dcf19547734fbb8caa096411545038f2a0d3227ec4fd0b62140a7d0c7771eaa3d2400a8fa09f73197c02f82c50a0a1f0a226c03108993d5632f805f0eee3d541154fb785ba19b474d4e2585ba3892739ce731ca914f629e86d902253ed632987eb0fd239f46898edd0a3611c27bbc05d1eed3ece20484309f630a5c3154faf8aa211aa7d6c40d086911362a1844c9f5710541ef4f5b80b63d6a7d4c66b1d193e9e2e885549c87015c7214ee79dce39b27bfcf7f08e13e9620d8fa38bee38e27d0c33d02fd3e7e09581129cab00b472a46378c6e11427cec15308e53e6e161822a9f330f2c1b84f978c7a119a331c6630d053e561f984289cd70d047354d9d84ee0194048425784ae36746c882551b2d3e4e2ed81cc9e773cec2394f8d8aaa16ec27d4f6b8bee079a7b2c5f103cd1d062a887409e87019c23e448180ce1202774c4d7014939ce7398f009dcf3b9c7804ea19e0218bc01887eb1cfa1142491c5870b32248a744c65308e139b602b82c30caa08aa735cef31ccb3ce47a44e5589c23b723e1c7c31de5390e7ca865f05861f0a6ccc5f11c71364e39480969b1f17540e647c38f861df4115425784ae36641288d9284af095c1348d8e9c4b19b4120480b8d0a3daa240c6650901041e0c4810690130fb471248038caa3ba23ffc1f51d411f9e7368e6a8fc3110c7c947df80a23d0a3ecc05f1ec915360f7854c8faf1c9474441c3835e070a0ebc1b103ad07760d881dc8fab176c732420383de080a103c1ef040d07160d781c4838f06bc0e341bf835e06fa0e0c1af0381113621d844c88a710ec22947d386ea390a0efc1b103bd076e0d881da83b306c40ec422f83e208ba239c43d08e508ae0f8822a845307c411447c7882e395223ac43d08e91ec62508f8c8ebf1ec43af47c58fc21f7a000c7d900011f063ec87c081331ffc04c47a18ffe1f1a3a5c7ff0e951e4640187908e9f20243a7473390121cca3cfc8090f89042640581088f27202c3c9460d8fce18322d5c7d70b551e763ea85aa8e9f1f4c2d543c98f420f223a2c79f07911cce3ce83c882131d3c08440998e8a0262000c73300013e5632f805f0a0e11c27afc1b51ebd3d9e02c8f669e93017c7a4433b888a0cea122c1f504893c560f98f14840b18d41024ef380be3bca767c4471d9d3b562f58ed49da3110c7684e69881639a2765c4431d95389e0da8e26822706e4089429983ee0a62120c1f5048108fe0fa823e89b3111c26c41cb836a072a0e6c1b50399074e0da81d2844307cc110421f83e6087a10dc1f3043508760f9821c847b07d411e446588861192235c44308d512062228480861b07e4186421983e608620f3c1b703cd07b60db81ec83cb06dc0f244678886119a231c44308c53dc63378f709d9301bc7644ed9882a3b62745c0731d153ace2218eb29f2713cc2334f9187b20f541b443b5876a0fbc1db42bf82b6007a15cc2b9079e0afa7c7c4b31d5538f62508e3c9f1b00c471e4f8b8282005405f4ee984aa3ba27c4c0671f0f19ac7554e9d80ce3a727a9c6431ea539362088e4c8f470c3c0a3477d8f461df27adc2571eb53e162d785729f07135c27f4ee983e20b147744f819dce19da7bfcf370ced39162ed8e449e9b07d47a64e3d887618bc71e4f7d9cb6107a7bbc43d1eed3c4e08785c08a9f153c7894f7b83e20b34115445188761142116c1f104593d6e0f886551eb53c06317867686cb01bc0fa83651e013de6012819300f93dde2b184729e6b07c479a4f7580da3a327b9c62f1edb194433b4f4d8ce23d3236ac19f1ed915be2b786d49ee3111403885710901201e2eb85569003199423fc44500ce11fa353c6850d4d1fc640387f08ff320043fc4f57854a18cc2728f569edf00540734f6d806e024a7b5c6a70efa1e8c3fe4f698e4a17bc303479b90161e6c1e44efb881e3bea7a1c1f104a63d0a7b3c6590a1e11c27b2c3411e913d8e2078e2e9ec3111433284b908fd15760cc80928ab315642d7855c88d3110c2344f5f8bb20732402c727012d1d461e782de8393199c13b8159897e) (ReplayFast.packedGroup 6 0xf741eb82df169e0b0c4474b39843a07cc30a801e90f30f441ee82bb0e0a137459c85b30b7e1404738887897c31afc1424b858802108a439c1b9037621cc43a801e96c32d8427184df16b92d865b084e517b921e61ee81b907ae06ec0db82df21d620fc00f8877107a2e14439483f836e21e443a883f170b035c5bc84e5169d2ce61e883dd05761c142df81b9036a16cc0dd84431d76007c43b881f16722e1427f88730a3602ac5b04b85897612f4142885b170a097c12a8baa970b2ecc1248bc096730f441ee82bb037606e4221801f0c2e16fc2d9846709fe06ec0dc8443003e06dc41e887707ae39c486b90eb0d82035c5c244dd87a20f7415d87050b7e06e42d981bb16ca2f0c26e801f03e6185c30f8bb50542092442d8be317c212c45f38bed08ce13fc59c87791d62406c87a4bed83e62d941e883dd057616fc2d98bed10e613fc25d84bd05092fb60da80ab103d12c675584b309620a125f1c3d107ba0aec0f98bb516ca0a840da881f0b7e16cc225850117b302ac4394b39837606dc32f805f167113761e883dd05761c145e18b650d4206ec0db8443088a2f845f3802d0cbe017c26e8bb5054218e41248edf17b21db226ec615043a13745f6827d169b03d45a64bd98eee2ce67cd8bd889bb091c5e1844517ce017c32f844317c200b459c83dd035a06d41eb848b0c5e2f8c3db87c108a2113c72a847108e6172c26e85330bce1d3c3e5851301960b0c16f8823015e219a5f1c05f0cbe06ec0db877b1cda2f661158f4117011c162df81b90b6606ec0fa801f088618542808be316ca43c45da821d04da09c45ec8bed0e0a2fcc38a8bf0a1e306d415090f0a1eb1afc5f64be38b6616fc2218501088a43bc151863510ea2f8c5ae8b5f006643d45b18653091643de12f8fdca1eb16cc2df84430a020a8c43a8be316ba137c35f8b6097c7110c27284e317c62f72879c6bf17bd2f8e22186c117c543be30a8445088606d487782a521e321d40558820a1df06e40da8b5d16be2d54319821d048e09b4137827116b62cec5b18029094a014c32986770fd61fb473e836f08a201f429f81850322050c5a850e587a20f7415d8b6516b206e40dd8b6721da07d4872801f048e097c30a821d16a943b65b38b650c5a0f441ee82bb16b206e41eb81bb16ae0b8416290eb05462d540f98ebb003e2d742228b5f00be122c40150eb837206ec4338865003d4396328862d037206ec0fa801f088611145ae8b5f091619dc3f48d1321c943a61518b54a1cf00e459d81bb036e03bc06f8b4ea1cb11145af848b1ece39c45a741d982a20762811c67300e6408a871c0af0389438611883a5050d437e09b83ab034d437634a869b0c55436e1fe8349084643663cb87a88d131a242e050d783ee07d416f50d58bb2028c2e050d38b92412222bc52b08ae1332868c16f02ea007a867c5350aa90b9e19782e6a19b104c2fa817703d1432e2e490bc83cf17d40b281e6a19317d40b281e8a18f14842f190c58b9242f43e685faa18719e423b84c2a18302e40e950bf8b7616dc2bb50bd87da02a40e24e0b9c0e313c2468e0aa17708c417142e78c920882171c2e707aa0b8a85cc1311ebd425e1fb9096a16f1c94857c6b1215d42d63928604a13b1be484e50b3826215527c8c2311f220b82858c16903513a761b68e9d0af142be20c8720a15b175472441df85fe034c0ef4433881e1ca421950ab88160b82854c671047d429e09081138a76044a852c3ad1009428e2ea90a18e52426a219c3ef075210ca84fc06b047942760b5836aa13717bc30250998be6052a84bc12f03951e3616a878d0a2542562058e66a123424416a50938c8a086a848c7690f15423e1f98efaa11b14b42e98f68a117174481e508984620b82843c3cf07960f3411882e10e2a0da2842c78305a9420e377834ca10308e4786507f8de61bdc83ec69d0d2e18aa83dc3871dc541e61d0842ea0ef103c217507584120cc2839c23706cd41c6111834a83bf10142f481570dde077c1a6906f8f2e1d92836c64708cd41ae336823ea0d317bc81d50678d621064170806b05c9419620c82dea0c714e40895061856a191410f505f87e210d282ec12f0669416e29a8574a0b308941a5505789a2144a82ac06b003d414e0718ccaa0a31e243cc504f87e23bea751cea30a2541362f88e3ea09719bc23d504787e2411a824c1190385411e20787290869411609e8428a087103c2195041881610d27cac5d51f2940fe17f879aa07b17b430247a18f42139a81dc5d10c0940e61d68096a06f1e840e3478d8f1a1f3a3d0c7a10eb540d6337847ea067192410d503189b2170273dc409073638b210cc04304311eee11882de8e8b18fc10d472f8baa39ea269c21b0432183c0018240890317540e843458e961d9a1a1c051092e197c03e87bb08e500ae31c802a853f00e410e429d84b600aa049c155097205ac04941558972120204cc1ef087a1cfc39e8eb10eee344c76f8f4908e211cc14f829d068a0d0c0aa87450e5e134c04c4e3b80d238ea817c65f04553ede0358fb69edf01a47b78182a05b012c03e502b85aa1e243a250298c6219da813c06d1f0d1ed60128f790f6a38f231bc5470c6d38960358e24a01b010c80647a38c721e8a812c5f51c71408e32580471fb1408603783590485407e0218649065e087a80ec04108c9))) (q (ReplayFast.packedGroup 6 0x3f7259ac65300a6029c59d81ad036e00a47b9862f0fd61fa473e8d13089e11c423984db0a1a142c6f0879d0006374c59a4b5596762e7c0da8be917ca13d45ae8b55018a008401f8bdb05362ec47b98eb50a992e461598d10971f13d427b8bdc97130084014802717962eb427b82b3018d2e060018e7096ef18bc22747df8cbe1f7a5b5c6bb173d15f637c857c96d32f442528bca96772e7c12384bb16d62ddc5af81ef167601ac5b44b7f8d762f3a5bbcb7717a209945d64b7784d609745d94b6b96b22cfa5b4c4bb16d209ac0778b7e96d312ec1238bd104ca2eb44418b5f807e2d7a5b3c5510e122eda5b2c6f906e12d8e0b581a496c306640464b5f8c8a0acc10e4b5d89ea37825adc5b90e452d665ac803511052d660da81bb110637845abc69f017d1d0e242874296ab01042798de096a70f741e881b503760304062803f056d2d462468470969f00d40484b4d837206ec0fa8073003d2d2631682590ced2d1e76a8b439c66108a5a0c0731ff92cf63c087aa96772cec5dc826b17812cee129825917a12ce60c685630685220e0f78b9516a603ac07a8b7100c22cfa015c0330c722ce401541ef83de220c3638ba889e3190c01d84bd09e12ce673c844e94873f2c41f48858966409a441cb9b172a03e45a948799ce22e0a43bc7e51e690b9e02182e690eb12147c384ad168e122c5a2487390e612942558bdc90e72d2424e8b4481cf0f741eb81bb036e039c753833a90d70d64144485b80be200a41fc25f203520f602286ea9047014c23948218d0e3bb23fdc62f0c622f2c0238bac8e0b06e40dd86271e1513c627884668da3127473944bb8b720f5c36186b70e4107be0f78b948963256c0558a6083df2e7c25883d107ba0aec2df85b30b7a07bc36887050ff600ec01b85010aaa208c41f84bb107a130425b8bdf10422f6a41fc2a509ca29a42a180eb105b39c45b648238b7a16cc01d80370aaa16fc2808705054a20b42728a690a86208c7c38b8e905b00ec25d882d107b03e45ee482d9f0e2f6c87988218c6a097c32984951041208e2df85b3089612242808a6090433f2410247fb8da22cfa382c0210b7e16cc59d803b007200dc2808b5d107a2d545a8870516c61afc5b08b5116ba16cc2de85550a8629a2382c25f0a9a1dcc3db8e3c8da303d45a94657837606dc26ec2dd01cd12ee25d804700762d0225dcb4500722eba0f7c3dd07ae07bc73882e487b71f043fd41ef83de03ac0dd81b701ce2dc20f7c70507a20f7415d84b109ba2e8441e85b30b7216fc2de8e1500422d5459d863504ba3b7c3b68777104207bc5ab80511e6907be3428b550c6a008412e8edf0ee21fcc3498eb10fd61db40f780090016208c5b1866704ea3a6c1ed8b5d16c210ec25d872d0da219f431544bb8cb22d7c25a84ba87b72d6c5aa81ef0012002c1e883db008a18f45a883310c560c4c368886b0e5a195c3798b6890471944256867690430f441ee82bb037606dc42d8a0a8e0b2d4c2d985bf096200ec28083d107ba0aec26e8ba1107a06ec0db8705104208143b887f31eae03ac06e8b78904300ec0dd81b7175e139452182c701ba2dca382c03b048e1c145d784e514860b144108baa8e0b091c01d825f04921c142728bdf09fe2eea382c2f11485137626e8ba089ff199c12044dd8b6616fc0dd81b91d761404258803907a20f7415d84dd21ce06ec0db82a50e0a1394521882101ce13fa410c5b907ae3a7c12044dd808600e40dd81b91d76008410790e709ba1c1607a8b4489bb0a940da84e50c663d5c521895d14961fd416287b7089e114c08f8b89167a09c42528b90897703bc5a744b187a20f7415d85bf03720f5c2d981bb096212ec0f981fb1d761c14416801f0a02111426e8821054a43bc5b38b5d16be2d5c87682e1058a2d8c13e86811676123444148218b6616fc28083dd036a0f5c5b28bef10420b845e182c5110a02bc411482184de2d3226ecb9f07a20f7415d85b30b7e06ec0dc84bb1d7614040f9801f105a07ec25883d721de0b8441f44bb89620f441ee82bb03720f5c0dd84bb09ba20f4439887505c207d400f844310422d8443b90e516c61b245b54877888613945cb4821907a06d441080ab16c921d641e81bb036e43ac41f8bef058e03745c0483fa1d606ec0db80e7037206ec27f81f5003e110c41f485b858e039c5a7483d907a43a45b244dd897612c41e883dd057616fc0dc83d70b6606ec2808443003e07d417084dd09fe43ac41e887916c920f615082a5176913fe27f82c705862f1227fc5bf0b7216cc2de8b75058a2e0a26ec1bb036e039a25dc4b107a20f7415d85bf03720f5c2d981bb036e2f4c5ac8bd5175a12ec15385010886007c0fa82e1177243ac16680e716ed12c61e883dd057616fc0dc85b3037606dc26e8bd316b220b45d682a7097613fc2808443003e07d430f883d1772216c12384b1040a2f343b6865f00be1ddc11582c101ce21dc06b8b7690b707d45dc885b049e1afc5e844bb975a0a9c0dc81bb10e6138c2728bcf1796110c00f81f50c2e2ee423384bd09762d0c142824d10b520b65ac8bd307a20f7415d85bf037206d42d981bb03e63aec00f85011796139443a80a9105921e65ab8b4f16aa0b0c15190ea8e0b06e40dd8b3889bb13741e883dd05761c140dc81bb10f20a8c1528b5503e6007c1528e7116ae) (q (ReplayFast.packedGroup 6 0x39e673c8a9d01a6273a73cc0d101aa2802739cb431dad2d6e0f48e3900d203823fdc3f508321ac41478e6f20ce0adc18e87fb16b6392a736ce33083d397e00a817e9cab0bec1798a189c9f01847b54e4598223474032823c9c7b0a3c1fa80211c9e0ad227cc45509f1385606985eb03b92fce22a855897e317dc20d8722827b04f40e94bef8de618aa5bcc5d916f12fb6056810097d70a4c8024be98bd207725f3c7a70eae21ca5f2c3f9017a0aea359c6b320092f8e3d7842497bb0e5c2114bdb829a420a5eac0d505a92f4e1fb8b9897a3055c2f481da979f0e4c21342bd87b20af25e6c2d517971e0c3d24bc587ee10a25e1c08b04120a225e0c3f5042a2efe14782b68d571aac357862a96ab102c5aa47c389161f0a5a4c65516912ef60da90d48f6b12843da4bbb80663f8a5dcc6531ff52ede24e8ee6848b0014722407380e609125a8c05316a12ed620a909c976714d485941d98bd207625d8c3f720b92ebe1f59048975b008c8164bab84be40525d0c0311fc9248e2cb89228367015c7cd4109836604225c1c3ed17052e7e0199006973b017c817457b894615ea31bc0310c6d2e662ec9044972709547364b91881a3662353c50f0cb20b1c3534b8f8e0637f23eac1b50fa91f1e0db87c6971b0fcc0e742218c8a08823b5c6470ed52d362228b4c9717011c7e84b89808e3c525c3c40d21912e0e2e790e29703173c7be90e296ff17c43024b7d8b9e108c72d90e296f73acc7a982b496f310a40e8809b1d292dd609d81d296e708c47864b6f8ba614b43004b6d87ca0be420f4b6b8b9a42f2439c5cf10e50a0614783f9056a0adc05b80b1003e08cc14182810d6e01841714b69846a18ac1828e4a846b08d43578e6e82971c9c0a54b67829e386a5aec397084d0d160ee834502052d661fb81ce96af17a40a881da96ab397c2184b3f8be21cac30347bb88221eea59dc16308260d9a59bc3d9079a2cd610482b690f30b84172809b20a921d62078aee90e702ac0e2482d88321ac438e433f878e0ff419f841e87930ff4175828d083e0f2419fc33f059d088601f82b304411fee1368f4c8f8700a431786530f8601f439f873d1cfa344c228858310451f0e32980290c5e16542c78f3b08a11ee634286a4848b19cc74685f5048a07a2396c7110e261cb23d1c0511f751e7673e8eb10f451dae0228fae8e6b12fc4004657806618e422845bf80c6042c0cc817e8b7b32e465d824d1809031e0dc81bb018d13767c0822a897718bc250880288e32e5c2448b98840f18e410341ad80be06b2103c033040d00860108b3f16b22e7a193c0330c723b7a103c44f1cf23b7a010cb9f097600820d6c65f0f85039e31c8206804301d45cf8883004212147a98b69173a1264252887317b6195c001887501ce1e72063c1f3007e007a010cb9d110601d45cf81b5037606b4222847109ba00840148027004a2d345c78327018e1dac5c844dd88e2220c26e87350b7a220c0d6847109ba1cd422285bf169a01043dc45bf910606b423884dd0e6a2e7c0dc81bb0f723aec3b58d1117d62f3c5df86310b7d1ee67388bcb0f3b03bc5bc476b8c86404a39acb9f171e000c6f044dd88e206b44418b9f09ba000c0368b5d0ed5137623884dd0b7b16f45b58e710e6916f65bf8b9e89bb16f4317847111062cec26e8bb9179e014432b803d0f6a2e2a32bcb5d173d137673880ef16ea13742dfc051100516f623881ad088a220c0398b4d007a2e54077882d0b7a01cc59d80ef09ba19442a18ea08b7b11145a6803f007a01cc32b85bd0b7e1dae5e7873581de2df22dfcb3b173e06d427a80c5053616fc02687b48b7f3f7c5b945bd971603bc5b644dd8b7e16e42d985bd10f111c6238800301f603c43b5447188e2220c26e8b9f036a06ec07d80bf0e6a39e43ce44dd9bc2220a238c1ad088a220c03a8b9f036a06ec0108029004e00945a683270c8613dc23580c705662d9c5c34327975e2e343228b5f056608841938286835b220c03a8b9f166a06b423880210052009c01284dd0a2e1ee427b8b968f7306d40dd80c705662ebc2658f5289bb2e7c0da81bb171e031c1598baf170e190c5b3846a88e32cec5cf81b50376137407d80c116ba02fc3fd829b05661ee42388d108ff7136c5bb8b8e89bb2e7c59d8003007a2cdc3fd84db09ba39f45bb80fb171d2cde01f803d00062cec14d84dd1d6215345c944dd89ba06e40db873f0f7a01f407781851732194c239855f1ce205ec5b6818716dd13760dd81b700a601440268bbd09ba2dea3fdc1b5018906b60d68bcc8f3b136c27a84f7179e3b745e5473596762e7c14d82b30a9a2eb20d6c053173e06d40dd8b8916762e7c0da81bb035a03045ae80bf09b613dc5e7829b05662f2c76e8bad0f7211c639a854c835b194c59b80a7167606b40da8041007e1fec5e58bad16aa031414d854d0eda1dcc68987b708e211cc22784d10bce146c3ce4b5580822f2c3298b3b173e13d45e78fb51e012cd64418b9f166a2f345ea805316ae00845aa4b57836a06ec5ab80c096ab194c59b80a716762e7c0d681b5008200fc3fd8bcb175a3dfc5e784f5018a0a6c2a6876d0ee6344c3db847108e61434285879c966b2e7c2df85b90b6616f407780fb16aa2cd45c18beb17022d7259ac65316762e7c0da8b35171e37840628021008200fc14d8baf0c62) (ReplayFast.packedGroup 6 0x3bae1cb8d2e9d0b3cac7e74bc18d3a2f02738c0b70569397620b86b10d6a1b5a72bc17706d52e560a7834c96d31a8416a4305820a24dc182859517a62cc209ec5d9027908f68548e8b047a01bc2bc47fb81aa147c0814305860a0bec1fa87fb051e234446a8a3f04120adc346869d0d2e008420c8b68966f0ff41bf84228ff74414182cb371cba2e5414784190d621fec71e823505ca1a7c34e86971cae0c140058ef89cbb2cdc08290f1205e34ba3ffc5f708361ffa6dcc37f15c92cf68838ae4966f041459e8d411d362e541fa85f7083638e46dc839d0ffe412410483d9166e395c34f86c31df200d41424db9883617dc5ca8d2f205e0c048244b3d967a3a6a6dbc6f90e452ec61808db6967b06dc0828bb10f4a0fd459e8e5d1b6f104c1ef85f71f012ec62138397126d2cf63d283011cb91f1e64980e919951a561df841e8ad705940d242db8d2a401215ec3f5057a0cc2156c20905710a061cf8b62820b041414082ad060206d41fb841107be3934097839f06622ec432488d51f620da411882db20890ab614082ad02090b3e59e82a8855b0e7c18082ad14f20f941674281820a36dc2b582fb05f2234446a8a3f14f210641d582091c960a022b5cae507fa0e0421387a50f5638c43a587c714f215ac20c8fbf0bee2c8c71c8b2b015a032c82e47c791aa23443e3856a9b6f04145728381154a0bcc21387a51c622a9487e8db697cf40b44394b359dd621ca35ac4190d6a0b843388bf093d32f9c21349638156388a082c105073e2cd2262c0d318a504160828e71075638f478a8373098a391c7bf89630f4a38c46dc89e8898b3c541b989a5084e0f9c5728a790f4a1e9c1fe80a9170238c474187571d0a07140df8b6b0b42170c2cf8115166215ac20c81b70bee2cac86481e91c722ccc0ce80cb078e131458a4e71820a0eac72a8373084e1e9472ece311caa2a245728aa5220236de5048ed516552cd60828301134a2cd47388db69be708c459d4db787ce29e435882f9015236dc504840117aa10926dbcbb502c62cec595908116e63dac11d8e8d147e032c1ca84271b7e36dc3d585051cb92cd64d283e706022cd4167cf41154a29e45da83ff051a2ccc21287a51c621e0c5f48a0902c62cec7b5822301960b3a59ac9a507ce0fd41808aa5176a0bcc1ff8b33084a1e947188be921c62822082cae52206041459a8db987fa29e4723838116da28245eacb2b0f4a38c470a4b35851e391c35890f320ce3fec75a410587fa440c4d283e70702108c3d287a70f5638c43ab874b10e62cd47428a7905f202a45b590bd037e2cc42e18115020a15ae5048e151655041635881b70bee2cac0828075098a2c5403d851f1b7228fa262c6b108aa14ac74784c50b7615aa082cbf1020a03f406585090a0e37cc7b54b35851e34bc17d83f5164628fc34f8b3492c7107c5b683e712c52f2e53c8bd517962db2881d10315c944261f3887297ab2a9453c8b2b051a2f52883ca3f044a2a92881d103220b0bcc5525103870234ba880c783147e2a94595822501aa0b5c1be90ff8d421bb45f850fd883617dc84e4e3d8d621fec87e8eb50d1a38f287ec417051e1ac48338bf11e9a39ba87dc4011c2943e60b484790af143d62d785bb0a01439e3ab82f921d5439609b830321cd36e603a8db921ca1b247998dbb093236da879c28f08321ac441686d70ce239ba723c6b101911f1e1fa8417212e391c05880b70b5a1f1c725801ea1e32e5472650ef8b863922876c73902050afe0b082be9f77018404840bd817a3eea875c7a7084943a672e8766a1cf056c83150e59b721b2414343c78a3e11bc288437d8f261e0c112837d078d3c8629a8f20a183101c0ee4e4b83720c0c7254fd181b63f4284fc139218132fe65f909f1b49411618081b507ee04bc5d883310c923ec410e8ecd007e41125f4c0d1080e2fa27efcb3b02c63f7c12050e3882a06dc59d816307be3dac14890d580d6038284ed083212d0f1e82c83c7059d42461098ef8a10738e404d8b5aa0bb146c08042ad87ea105418081b5025e2ec41ef83310412085415681d30bb21b8c30d86f306d20dac0378240a0ab17dc71f504987be3e0671c80a116b527a64f48add0bd627a47c081dca08b16b40e94bc38d022f0a817c3970702245a6f9c4831be540b672d8424a03738cc212501588aa13f2809c39718d139c618086b108320a3c7258eb520ce39c2803ce3303b93ff63fb86a49ff7374c72b4fe587fe10044e74fe389ae2d6a7efc06b1ed51ffe3ff806b1f453f76112837d1b490f761ec83cf07ba3e6a7e8c0d9003d0846108808b05110c161fa8e4b1cc60c143154fcb9daa101c8484fbb8bb6074a5f7c6f717dd2e662ed83f717321f5421487c7048a3ed6093801e9e2b0bec17c8a0e8e731ce43d646d785c23c54172456b9d9a170433786d70ad61bf27d8c4190dee1bcc7cd4faf80821332785c4291e1607427cdce631f620f7a7c0cadd01a627a27bfc40107fa27a27a0c2f31e770be45224a8987fe2a2278ac06b04853c2e01e80c29ddb0744214803d1e053b9e72d84269dbb0824142446b88d6133276dcedb18ce34d40768ca495130ff45444ebb81ee319a75ac4191d2138f60718419051e38f48338dd29d4f0c141ef4e9f88b21b8432646138c26183c37e47f381c639e465b47718fe61dc274dc0e3194a)))) (q (q (ReplayFast.packedGroup 6 0x5ea8abc0b7025a072a3c3c35d07650d861b08786a2070ff4881515598ce30440748ca4a1e700148795153833a07a2815c0050006037a10dc21b1a151e1e08887858db20c32189c2ff07d606bc146840305aa40ac3c287870b461d5c3bf8797038e0aa4189834c9dd7101477541cd8bb604b40e64b7382ba2dca05ec3f901793c360a68f0ca2a309646d54b758bb20fe405b8b74a06703441a2499f8232267a37dc6fb0af13c762fa8f288ab740cc8498f1d171208642ad514f98d23c74687514d859a36aa18dc3e30635073605c81cca2970c7c72251498dce362a7f1c5b71fc52e563b2879717291cce14683e90e65451e1f98fac97cb1a7c5f24b9585fe0de45ca51459686385286cc2ff07fa42a486c834a966b2cd470a4df3802e00446f9514384620e9459d4e219c4243c28a0c20d057144fe08f8ce8a2070dd48814e7587d639d42e6513d802e004406e513b802a003c070513986f20d3289bc6dd166140fe201903e9e230fac08c8f11175d44d637c8f28a23344d488c8ab0a26b0e2c1bd8ad086d30c241b45133846210447375131896e023a897cc691a8e03e469750db85fe0dd486d430b86160f7a896c015000e030218cc379063144ae1f38424a0f3102483c512981420aea5f3c2f307ce2f9a4cfc11d133d449e0428288a24b07cc0fa8282a247134428d85129ceb047c73a5121841602ec15c474d8e9a109a88ace312229447e35882e0822f0f3c1d34109822e04226dbc4151b6d44762048431874210c288dc68108aa133288cc3811555445e1c5841e967b104c59e431186220aa288ac7a516d920161d08804a2270e2c2114f8b807a3e2a5b9c30716e544461d080968ff701e43fd50718dda41c21e1c7271c8d0b5e31f821e85a70b5c1e182d2a02b14ac80a464d88be1932881c7d321b2107a2e6c3eb0b9a047c0e150a987fa108a837c03702812f462028bd0a0d7183c3725043a15241ac3914fd7808e3f5a788c7590f220c62775c1570bd20d3483781da9d83102c2184e858c761b9273ace75063538b6003800f01192fb625b857497ab031463c468f8ef21fc43474b9981e230420bfc31f02fe030a155c3e505551fce1d587f2874f0b94170806b1ba50c7e006800301850c1600c800b017d0a667888dd2820b0a645ea8b2b060a29e446a88d11c5a0dcc20b81b7063e2c0c08282f90bee3e9435881e901962fc421384830f561d2c5f68d3b1a662c8c2828b991dd50c7e7168bd505320c141f783a9074e3b048218c111d0a0c7a09fc461027e3a3a742c4171d09156e2eb85010b76156a775d103020138b67168b03020a24dc1828a7905f23baa742d00501b6018c0f24bd59d0a2c0c082893714120c1453c82f907ca10041cb8bd5083d3a1673d8e84843b087401c83309d0b28241828ae51c5a0ea41d38937147e3b040a7807719f63a146084e2d85321064716510f852a02cc774510b87fa107a71ac2e105c60a5471a50d78a6a3ed622a8e8e9d8329e417b8a3e9d370bdc514406f80de0b8a73cc1f703ea0b826f9c0df21ad0876198910f043905ce29a85d708aa154a0b6c17302da007a3f9c3011be5188e2028e1485330c143f98e7905320e741cf904318220c7c1fb90051c9e3a6a18fcfb522210a6618287f3222606d41fb910b039607442d68139063e0a6473c8e9a8533106c7d2902d03d2398c1ef8ec101420a6431190d0a2270c1488587f31cf244468818c66a21b175c75c510b860a1fcc73c8e9b0bee106c84150f38006038284fc3ef1df5410e88589369f6b39a401a800d017d39e687983a71e812cb62ca8b2c9b73176c1fb909e979714ec2e04bb187ca1092544cbd307ee06d42ed8fbf0faa091454447f38fe60c143938f410fae0414775893695133ed45e247f3a086443408283051e8239e43f980c90d422ec454489371b722f2a5d8c1b507ee2ec2887c3310c920cd2886d04316053ec62098fb09e833d04883d10715212fb628d8beca08739e41fb9042a21701dc51f510785e60bb452e5105851a0aa2880c0610119404e2fa81ec9ccf103c7334e799cf22692782ce5b16b939e68809105220e02a473c841b0bee24dc5819083202539e68809105060a39e488380a91e0a24dc1cb8b029e0b31a46538f051e23000c7885107860a29e273cc0cb1f4a39e2882c1051605395e1808e569b53103471c4b3d8bea05dc0f645df880e38c43c181dd05aa177c59e426384c636a2881ca7901522692880c40f1c590b6e35482daa1e743cc17682f1141d43ce50c82f7148943c628d90e381aa0402840ce5b084541762e6905c9ff739a401a8ffaa0e717341f3905d8236070a0b3c1672101395672a8a2905e22a42824cc3d1b5609346cd4e7187ea084c73850458bea05d40f641c181560702624c48b189140be6158c3d04aa31421b3c30106cd393e0318e4ea05b07a40348e38a00b0234734803703953d8e68e8ca5059a34ea734c03501190cce37183329c8b00d40474e3d8dc60ce265fc3f5042604e41984b3d8d421c82182c305160632fc59e83a71c792cf61828b03197e0ea41d3839b147e24dc03b8aa5167a0bc47224cbf997e0c1473d8b02997f3d8c8028a09060a2c0c7348ae5147e2a9459e80d105e20e0c65f417f800e05fa802c30516060fd4206842e848701941214f63860a3d8c5814ffb801a03027d8c17320e5) (q (ReplayFast.packedGroup 6 0x15046744c838a8a150c6ad4c7f8aaa41b42ab4c7d8c6a3162630cc611ad212546b04c61894e123c6b146038ba2180a62fc63104be2ee262dc03308a13166151825b1dbd2d360238b4d20452d860318b608a0f01642838e888b6b00b42da45bf867a157c2df4c5580a600940c8807c9803010c8054a63865e08824adc62f094a3d2a396ce651de116d6272844e89bb129480b41ad858a06b20e0c52d0d821afc06281c11939080e0328273012107060e0852d018a1b04600852d018a1cb435f86bb0d8214bc7c4895b0406327c0628a6300c216d43168c9b190e3264329805f04aa137433b82c10fd61fa40708e7d1a2600140478ba11eee317c0cc8c6094c701842da8a6294c30a8c76f45b59d6600ec23384651fa6023c32385d10506067c2da85568407256c2978f890a5a031439686bb0d8229841014a639936122c64c4a619f123152101c52d018a14bc28b8a6304be18c462c865514c219dc62d87eb05463ac41014c598c62097c6428c830546194c7e4820294c714b42978a63190a316c63e8a611d6618bc64b4a638c5a298c6418c5914c3015c5304a6398ba18b402c8c8714c3095416184dc92b714bc7c4852d018a1cb435d86c10f96315464d8c7f0ca6031428b825f0c6219dc3f58eb104060a8c64f420394c2256c53182031dbe0c9c26885cf07d600bc81b84e698ab125464d47cb80ca00e413780908e5b1b0464941c18a5a03143608c930e5a14b406286bf0d761b0429785170d421f2c21e805318aa3a84135865301de31cc632862d169213743f482ed1a26298c0e08ef09d4314b436086bf018a327262ac499193921be32391ac8f9714b4062852f01de31b48138c528e5b14b406286c10a5e3ccc64d852d0d820314649852f0a5a1b0435d86bf018a46fc64e84990ca6014c21e85170d4203bc3968c730c5a19dc3f48d131d12208c0e082f905da314c29782dd1b262a32396cc7301de12643298053087a1a8431686770fd2344c7448823038231541368e2518a507062f386770fd221bc530895b0e5a13442e79123035e1f2c3ab879f0e9e070427385331d41315617c82a305da31547db82dd1c4a0e8454651bf993a09ac63346938d0a0a9c34944dd8caa1372164c40107c60bfc20f82c90f4946f620085e51da546ee069852122c942a61c090a8a37317c420681e88edf0a8c12e876e8abb018c01b855ca36f092c6d551b580c2023a778c65f1de146ce13e8b5e87b70f6c35351b18b7616c42a951af8bae154a2dac5b50c0946b62e88e3682b7105c2fb8fa503d2056c7e8442186ea10828d5c4190e3946a62368510a2270f8c8894ea381ae3a8a8d3c3eb038507062e781c0a167176485947c380a61f0a5dbc255176d09160da824496e70e945b946b3852e1aca869c5d116fd3eb61f88fac8f170fac869409980be02621e4c78b07913e860348fa090f339e443c4a25829a2892083c43b020d2e061f68b80a3430f9c8d0430b83720c2a8d2c3ed0389468e2c88948a34342040e24ff182463fc25abc40116ad430606890c0a33f003400180bea2f745ec2fd51558bca1d543ab8e310fba077407985fa97ef45545fb8c0301ea314a8c2c5570aaa1b84020846697332e648c28c0301f632b28cec5bb0b62155a508c2f91421043e0878142a33307cc8cc509187ea0adc84882ba827b0fdc09e4f9f8a723e7a12ccc111a6e096468e4b7d87da2df28cdc3e7038946660fb82b6a32f1a340104ff18a763fc28cac16b06cd2c1e29385250b222c1a8c9c5c515fd46467198bb0a31f17242e385c5132545e61f682f517013aee8bc8ebaa31b31bc5c2518b815624ea8c4c467001218aa8c3c86511020bb4436486585f20bcc4324f9f86063e7a7f8c3031fe1285612a8a14a3033acc8c05185973203bc0798c18a30717242e38996a3031554197855281bb001400180dca2ff17242e289a093c300dc19c49ab93c20e541c089aa86d31054379836897ef03bc0758bf68d471a8c23a4c6f87ce0f944b246a387b61a8a07bc0f722fe4604637492d8b3224b28c0c0e9183145fe07680f117ed45f60338039012145ee3b081da81ef32b462980f718052e666528b991a693eae05680a9128926e62009006925b161c2c8892c91e30c047d548ef91de0e0447849b7936e26e28bcd17918de03d460c517981f203ec5fb517787b20f3c19c4ebb9a6a3aec6084afd8b0e164457e517582ca15d231fc63f0cc545ce1258d0c941b171c4fe4a0b941628328b8c3290ab145be2e38af49a5338c476b4a41858e0b0c69449b993720bb44e44a0d94820bc41768a0c9483290417b8a14a2db186c30786e2866707cc0fc8332a2d716642c888eaa2d31644502516780f6040a4d6c9ad05e60bec4d349ad93920bc44d643338c52185c19949b785f20bcc4db51658bca10048b1c5fb0ec2077248dc599123545865a181dc93c326b41c189e095d7165c2c88aeaa0b3100c82c4b1f8b8e171458f491b8b22246a505c2f905e60bec50550eda1da109a72fc00d1cbd457e313861d0df9396e007800302910b2620381b105912e0e5c18e5b176139d6174828d05a10d2636e8e74859338c43c9879b03ae0b241a4434f87be0d3c16f4ca1829e3282218c3f308611e167728784972b10145ca515d8c921b9289bd13715952ece2ec8bb28edf01f43b78edea2b717640e8515980d2) (ReplayFast.packedGroup 6 0x379604d803d0015376e17c8ee7217936ee1dc8d2e9b5b04641c48ee7037d316e31c854318b536860c388a29b2f01b423e4d918d0e19ac3154d258c5e19442728fc6999723c437e400b801638ea641c00b1905056e005815a998f002c8c4416d801605b215fc00b057d2a260058a889977002c7e84cb980163e6a1eec00b07b92fbe0058bee98af002c83f4b7980162de243cc00b10f1208600588209847002c83e46ab80161aaa607c00b21a12dae0058e929677002c86e4a4180163a5246ac00b1ded18ae005862a803f002c00f463f84f618fa467ceab0c321362464c0671f1d23060218fda916f00ec23248a3804e013c03e479d8216066401b879c9137199c13b8242912f023c01b81d2911f194c81446338c6600cc15190f6911300dc0318199011d21f62908e1e90cf10041f385c9038a1d5c8aa90ea90c314d42a9485f83a615542ab80410c8e13b423347f185461fc20f7c3d9079e0cc2063c00b018e07ba12cc25910be306c1298d2490bf09ac12a8c0e90bb0e1c17a842690b304bc83a484f869a0ef42114849822a3872422c39510770bec213483985f22ec2238c3e72151002e005847111a9206620b8e9090270f8c1c484228e3b17bc38d4627882a1c8230ec5f320b5098e06582628c2b332c8a68de4888f102c737426394823d8a12bc25704c6096c12f82491b59098e223824b04c516f66c58d170d8e34f41518d7c8afb103c38e4501833a15e2255c49109563102224cd911b2e094c61144479b4a093c6dd439b87de0e6a222cd9b1b4209546ca42078546081a221c3ff084910be87481dc860b0fcc217421f8b920f9c8de401d8932310a00cc6b12175004e20c8dda8017002c00981b51ca617cc2c388ce8027002c2ec85bc80170c1400c883907ce172400e8447088622dc10f87dd0eae0714053800b0a021a7c865887c801720e400c83e7003a0c1445b821f0fc61ebc854889b0fba1d5c70e81150c3a1854009800b0c4e16cc2eb86e3119211142e68423170a225c1ff885906020e7c4478b3b066e450c7ec4445918220e400c838b112e00741f38305116e087c3f187af2152226c3ee87571c3a045422285b30bae15f44648b6b10f9087e00c83e70b92111c2218587119e087c2f983fd070242a48d087a7014e1d5c70e81150892145c27d85d70b7b164446444498b0e110c22485fb0bca16447478812860b006441c83e70b9200742c3821f21521eb43e28305118115f630e83f506020e7c7268331111e082476a8fdf10b1111641c8e310f4a007400c83e70b0e42a410f43058bc6090628c85fa843f111422488cf113617cc0b5857c803b166440c40199dbe187430a80130016006400e885f01be228c182884f1076219c120884505e203546628cbb044a212473d821f197216f412780910982331a40ec5c910110c1600c801301be219c182888910c20bc407243058026006406f80d30026219c393840f20be3bec65283f310ba0c1440e48678e4e103c358882d1bb60b8c7a683cf20ed217617b82f110cd207640e885c90bf228c20d85f700321c9c7238b5a903b2074430885f015203541768c56803b228c39391110e4e40e40098f090d6200640708efb07de185431386e507e6002c00e844302823e940bc85591bcd3c26393840f02961c742f9915e9bcf11142248c9f125936ce06a91229b47368c6f382491b653bae20a85f703d23d141ae80969dbf14844604ea1881e0f7a732c4072065378606b8fca9bb71ac4172439b87363eca6c0c41b2191355e17f837b0dde3baa688c41b16b533fe2fa9174914b082419b48778a4a17ea438c2ef1ef920a62978f088b7316e430244718e4a21dc304852d0a5e22942388c79015602b44148e2710e111c6304852f0a5a002c00c8de108e20302672c5ed0ae9327e2f98574993b10348124c618816376a43bcce5091e327c64e887718c132766728495193e327422186c91ab133962218c9f088a355264fc4890942126c22288771ac5327622284431ace12246af4c978be217543024a618c6a2982630c4450886318470184a71c01318624a848f1c0d0c9e1518326983316b42144b97892e12b42518e0296ff17cc2e048a98912125462244759e7211d2425c4a1189517f62f2840522f511c623888a90baa004c22384490bfa17045bf85f1196e034c4254471888a110c2388c19172e17f4222849b10ee31822fec447089217f462cc5ff0b8130665cb84450912359a5cbcb97088a110c2478d5490ef111443b8d610d92359a43bcc97090a123460c8d731842185430e8d410d061b14123827f04fa09dc35f8d811aa6346c6968d870c6621da60ccc97091a121430e86150d061af412386c90d8635b460c8d351ad609fc13e82770c66351c6888d2310ef00cc02f887718b1325e2218d5f0d92355a624c4a51891230e1cf919490a3105c0f44813888a112442888c322ea204a3d0c0ab0f412e5e64e8c97088617f42ff8b971ca532762218d569937106c3938c9987de10d2409c5991025325e2218d5e8a8f151c2294c93806a3eba3b7c6350edd321e36282b88dab019436a418b809e062a642c7771a263e74116418b804e062c130807c8fe318d4348c7f10d212dfe2ea8b7f1ba5320e1f98b788b6b1904787402b89c200aa2b2c6330b6915862b08cff0aca35922b0c5630ac234122a0cc8319ca))) (q (q (ReplayFast.packedGroup 6 0x436a1e3c5e7078d08461d5821088631024218484f8be63b9c38f40bd826202f240fc4011071167e2cf85871479167e2e489570b8a28ec2cf8a2b171a166447a459f903e26d420085c5147614d42cf85a10be628e429080d31c2a1d9c3b28e310e6e1e5c3d2851108da15cc82d86ed0df205345138381109d207e20d881e908f0a3c5f2481f8b0e166451e90c911e91e361ff859f0b42144c3c687cf077e2f8a40ec6c308564492163c87b103a0d1a161c2c719b60b0c6d8481d87e24664346802103ee07e47504347864a227c179888c82af055c683426384c63d8c65882c519450c5602d8f351b0a0d1c6ba424f83ea0c5440e8dab049e378a40ec24904be36ba3f7c1f503e61124124825d1851087e69982a481db0f9c20085e5043e109407690068dd3214c76a88ba864b07d40fb83248dc7148487146dd85da035440e462587d621ca301c32b076516e62dc881e86cf258c884433987ce36b2199c3e7084a1e943d38e310eae07142cf85c910a64304445432d82862342192c419223d066e449801b0012052441a86dd0c2e18a4374913f1189050e0a1819b06ce20d40fc81f3102a0ccc1cb832d064a0cc408a83e703ea07e421187a50f4e38c43ab81c30b3e22f463d88551dae3b545a188991e1a2232192c83506ce066c0a18815072e0cb41fa832510f50cb640a86170012006c31486e50282224c8d681190dba33e2192c3d1033620541cb8367066617b441a8b7d1a2a22cc46285d30a6a1704196859b1159050e0a1837303360d9c41a86170012006c31488150666345419288c50dca05048d6433388020ff442a8b6511310c961b98325073a180a192c5ed06e6205468a88c50a6a15dc2e881f70022006c0bc81b718f6106c2e08f59064a46720a1c19b06ce17b420e8009003607e40f986f9211a1c941d983b7066618940a1833907961c8430481f5001200440f9852f011e2f82312c6250c3e185c31485d110c2211c65e43338bda2dbc312861f0c2e18a4371832b0ba214d465e88470aa9066e1b3883506660dcc0cd839f07561fbc30148478a5e331a301d08d0c051fbe1fd90c9108d180e1f388631d7e3a141fa888d10e23d1a0cdc3730c2e18a4372819b118a0f9c44985cd06921d5c1e09018833717b42e88861235a066c82d8d310c050cce199836703f21c945da8d5307160e04448433386ce20d40fa833307960fd48ca90c9108e1fbc44c887b07022e0484688b28fdf0d9c19983cb21920fd443245b981522f622d9c5b30b711116054844486cf423441a8e63106a232c1b388931dea21546f983cb0eaa1e4c64088930716413444c87ef07fa0bfc5ed4ef587160f9c73187570f4e2e12731d109116537ce459838b18f621542008d57113210547318df310f63bd45c04df3a32e46621b3c8cb106a37cc1fa8c7b10aa10042f4908d1e8e1d547188b5717a2076c40a8899029a0d9a7a3c8b30b9e0f9c0fb81f3038a029c15a4df38bde20d443d8da311662e0c6f94ef585d637ce742888c90cb37cc4324ebf90f6218c8bc88b2866707e40f98332865b002400d84551f6a46c419681409d0b17bc85b4e538bca2d0a1b3c1f503f207cc1cf836707960cce19881370665368e3928b6e9a4f0a845dd4c7b836e31ea68ac3e71ca52d9620981f503f205dc5b2484788020ff44234cbd8bda1802640c8150b1e232a63dc41b1cc531ce0688cc8985b3d1c5f8487f83ea07cc6cd91b71b8921a62f290c0858f1a8430a82c7058a32f2152c40f054913e629584f8885b07d40f98da2854b0a94393842c888b07d40f98c8117f2093463d442d83e621ec6a082a31a350a9601082a51cc50c560fa81f308890a961f7831505490c5e616824d1b490c560fa81f703e6342c18a8869062e345468686b705d20b8443f431790d207cc0fa8d0b001207dc00d831704920a841748d2718ca21fc35b8878862f07cc0fa8d0b1a721b0c6a0431583e607d468581f710f607f468a8d0d0d6e0ba4170888c854b218c1f983ef062a002400b82a522490c561f983ef0012006c2168ef51126185c31486e503e60c5a152c0bf012e1b0c31481f318e6352c68a82a51d0a21a418a8d7c9a6707dc0fc83f12332465c1ef4d318c3e004475f482b85e63d8a40fc81f015a20aa443d1151c2921362e584d109d12106426884101a6221a4dcd0172035213606880d510990a9e4dc8426854b0a9468a82a11a710a9615382a51a191b7644986dd118933ee0fa8d1d03e634340fa8d0b048e0024008824d18223f3c048808d1f8a3f0467d8485033e34cc698805b0ac6338431c8106a03707d40f98d0f1a3e0924697501783ea07cc8b98d1ca0170bfc89c4fdf8d621c8a410c2e510420b7a620c8a9188139e61728e7919753f46006800301812d0e5a181da9f97173c05591a09f9335443818d4897070ffc1758b829f8f1004179901b21813ece20b8d989f5f179c28f846f0a293e762e3852523793e6e2fb8d109f1f105c0054f7d829a075a7a5c2eb1dc53ce631d8e809e131d8443e4e2f881638ba5c8c3f30baa12045c884289def38e48168b789dcf1bd4378862a972346e46f28b909dbf0f9c05490e7234920f62f78729081e1c7a2abc557107a154a751ce311c353a562f9871a801717c46cc800b03d13a4e7518ed49ca7420482e4e3b8baa426a70fc0870102007a6f3c2531e69) (ReplayFast.packedGroup 6 0x943b5820285af34146f28cb4856709b4600427b804a1d041014025804a34fa023cf331a5500be15988f4804b00946bc8047005e346413d82b3886e080a13dc8f51af1080e3848d88808f00bc68c8203196a00946bc8c1f04f60acc6b284ad1a56307c6bc834305ae011c3358d84868706cc60f42b3983e06cc0128d79093209ec695805104d633ac0178d19040632d40238d850d7635fc1a18b48808f0144023880301ea18b463b8d7f09ee0acc78143438fda0dbc7bc42d7895e0cea14ecd850d72363213dc0251af200bc68c80470e121c3c6c48d5104da1a4a017c203196a00946bc8ceb005e097c13d83c91afe190c14e87eb1d6220fc2a68c770536010427b8f02853b307c6bc825f05ae0a746b242d7804e34ac6bc825f03f619cc1a182d70ce601ac0fa8e251f6e1a1c14483531d1a1ae442743c9983e009c6958d7904be00bc0fd8a610ee63ac41b787eb053a35943398343205236843288d051b0a38944358fb68687121419d429d8932223a13dc0271a5635e412f829d1d621fac1a1827b1ac90d0e0358fe8853b097c41f854d14c231dc14d8d7f09ee3cc2101c0251af20a7468c863104be080c0778c1f096612f46b28d710a0e3cdc5dc42d79eda361213dc653092a40a2101c29d1a3200946bc8ceb005e09ec0138d2b01d631dc1018f331ac9080e01d80271a56097c7a98d7f14c21db468985071ae21f8410186471bf90a763258047004a35e45d280ef183e0a741378065169a3f646b2866d00b2361428787cb090a3a2407587bf18ee1fe45af86a71afd0a760778c1f0c9600946bc8d2b17261dec3e082d71aca141c6b884bd0fc20a7216bc0251af212cc47a827922f909ee0778c1e804b34fc0128cb504f635c4808829d81d631da13dc025196a078e0798d3e804b00940308c1f03c334fc14e81b2804b3adc6b28d3f0792346424e8c1f174a403c695825319d6064c012805116720d0c24b8d050abe01f439e877711323614129805100fa1cf43bb8f49067a2e741608f6f03c6078435b804705ae09ec0d58fa085af1ddc5ce82c11fd60b5c1fa8f55210644a224ec04704fa12fc7dd43c9862a34ac69f83c91ae2404463b81c901ea307a1e4c3151a5634fc0e48770862b009c69f4099833233aa013c49d1aba009c60f80991aca0f2465a88851b0a0c546b887351af200ec253896287930c540798d70862b009c60f80991aca12746ae87351af218c41e484f11b0a35fc1518685062a32d45c986910ef10c560138c1f013235941e48d85093a35742788d7f0d0a1cd401d84b300ce09240fd82231f760a0c047819d1a0a0c543f88778893b127427a8d70893b12ec65a8027183e02646b28249093a36148138485097200ac6bc8fe118ed127625d8cb5004e307c04c8d650492196c24e802b18ee00d47de8d790972159a24ec0991aca009c60f8067090a12747568d7889eb12ec65a8033004e307c04c8d65049212d41e48d791b0a13d42a68eb10fd612847b944f585360a8c1508d7f18ee13d479844bb813235940138c1f00ce015c0798d710792361475784bb1af112961e48d84845b35c425a8568804f009c1168d78804f009c6ae863900a219542528633100603ec6bf8d850e5b1aec6b8402780a202646b28249045a35e432a80271e6a2e4c6c28cb5204e12bc0d94027804e1de43bb8eb10e5a20fc530848518ee3d4c6bf456981de32d2116c0991aca03bc65a84b5036703ec6b84099813206cc1168c1f092612346b88d5d053b40443d1422d836608b42448d5c845b06cc116848f1ae108b604c805f04920a720d9c09900be09240d98c1f0ad235c41168d5d053b13c48088d7f18ee08143b687771e6a1afc6c2422d813206cc60f85691ae213042368249053a08b46a8827f033a02520d9c0fb1ae206cc3d1c0f518ed06ce0138099049206cc3b68a610caf1b146bf41b38cbe017c3bb822b03660b0465a809b01c63d540348f3c813335e432b865f118a026232bc4951af102666bc849518ee18c432f805f04922e8c5d38657183e009c39687770fbe1e8c65a82c1013603840348d05190a026403e472d8c623cfa32bc6310cbe092479f85bf8eee3fe45c98cb48ad3197c1248e43196a15a46bc8631177223143f48ff918ed15a61248fb91b0a1af46c6422d944a197c02f879d0ef21ef411685bf1de1159e1248801053a018c048808f04fe06645128d50853b3594124829d04fe0d062bc8561145d0a76682863904922e8c5d38d510fb239ac1a087790e5a39f475885670ad2195c5cf8327053a146c4264a259fce33aa4b1c06703f6088c39a84b31af20244047863110060a0c0ce805b1a091c2e3858d5091eb1c3c6a848d1832606346758de51a091dc607d8c1e8d270ca47fb44e389c618d410287710d25231612f8a42917b0fc482048b385723f5c27e467f8be619fa0e1c3e70f4a1e9c71887571c3606240e1487b87c621ea1bec40306f91b7629086dc89f3175c27c45478062151a454c497115122b624e8c488cff05ac89a42118cfe084244cc0511bcd224e01b8b60912310647ef48618ba2218236ac2730da9141e24885068c7718ec78743dd87aa0f7234cc69917d50f2625b8f888133092404c43bd8f5a0f221a7c411069d0cfe1de833e90f70dd486c417f9cbe05fa1bec2ef06f921c61118a2490cb0f8c88145e787c6)) (q (ReplayFast.packedGroup 6 0x35440138d2b005e307c02e80251aba1ed467580471a321924159404780520a8c3b78595177500c60158025005e011c35d84cc804f00946ae802f183e01740158d790c5e2e940288027100634646c281f3006235943da870919d63624173864900a62d246bf8d8d1b220ac4157871906c5014e0178c1f004a35740158d79004e34640f9805100ba1fa43f6877706de2e4c26e80f5196a234463b4031805e307c0158d79004a357402e87c2805f00ac6bc8d3f006234ac013802f1a3100c669f805d008e00ac6bc80251aba2e9403280310c9e194c6b284b71ae2016c0298d7f09be081c68c826f1fb219241014053805635e40188651053900c60128d5d00ba00ac6bc80310c5e19dc02a8d710da231dc3f58e7d1a7e1c246c480531a323ef40798cb480ab00946ae802b1af218bc3f58e7d08a214fc3f48d1300ba011c25b8d650e122e847bb8d8919d634140cc879d02161dd468c4031805635e40128d5d006200cc6758d1904de407c6c480550e1501760158d791a7e09ac12f8269183e34646a88055886e362401587091af1011e69f805d1aca00946ae802b1af2015473e80931b12011c60f895b0a7e03bc65a916d0675024e0238c1f004a357402a8e7d0af5017669f802b1af200946ae8047183e09ac3e140559a7e1fac0128d5d008e307c0158d7904d63dcc0778d85196a409c3e18d64808f00ac6bc80551a56011c13988f4808f34fc02d805d005635e402383411fde23d202ec02b1af2017468c825f1a7d0176123804700aa34ac0158d79004a00e469f82691aa210dc7f786d50ac215642a08579161d016e0158d79004a357401a8037007231dc6758d190a86349a023c04700ab00ac6bc805504aa34fa02ac0251aba00ac6bc862f00aa35fc69f805b1aca216c6c2872d005635e432a80251aba18bc5dc87e90da216fc63b405b9a7e017402d8cb480bb00946ae802b1af218bc5db80571ae2200c252405b80ce0c5468c8d3f007200ac6bc80251aba18bc8138d8510063dcc02d87eb1a0a39f45d08099011d015618a8d1903e600ac6bc8655004a357431786770fd61fa473e87770aca31dc02a8d6522fa09e469f8d5117263d6c65a8d051bca1ec46754055804a35740158d790caa18bc33b87eb1cfa159463b87e90b7e34fa015c02b1a560d4c02a8ceb201a041a02ac0930cc236140e48c1f00aa3f0c6b2803900ba05546b884c11f7632d469f86c51ece0f6c6bf4155812619846c281c9183e3f0c6b2805d005634ac0128d5d0a0a3bcc3de8e7d089a137c2708d7f236631da049c1c9183e01547e18d65007201740158d2b004a3574049900d086e33ac6c486370f66344c7788fcf0ac1024e6a881c9183e024c2608d711f86359402e802b1a56363435e8d851a7e141412881ac820f354402a901f0939024e02a8ffe80bb072460f80251aba121424488011ac901560e48c1f00560cbc6954053804a35742278ba109be13846758d7f14c631da015c0251aba00ac13b8c1f1a7e014c246849f045a3592029c05319d600ac1388d1904ee307c13a8d511a7e07d407a8c7700ba1cfc758805501250176077818b05ad01560128d5d005609c468c8d3f04ee307c01482751aa231f432b4053804a35740158277183e09d46a88d3f04e2346412381550ee60dbc0778cb500a6359425a809280a7123462a402b9a7e061c68c810700ba015460f80251aba00ac675803101de32d425a8d65091a014c3b78656830f015460f8ba51a7e03d40778c77196a00fc0358fda82ab0984073410780aa024e6b883c9183d017602a8c1f005633ac0c881871aa23b24682405580aa31dc02e8cb501d634fa02ec05518ee00946ae8ba51fda346431c8667005633ac7128d3f1b0a03e46b884c10d8a35fc2728f570fea1edc79785471b1101560128d5d174a3fb468c863900ca13fc333824308220cf40158ceb006a024c02a8e2505b221e47e28d9d011a3594242815d1a0a0174083409389822d3a02accb500ca35c404980551ec2359202acd0500aa00946ae8ba51fda346431c866704860cf40158ceb08da121c083c561020d024e01a80251aba2e947f68d190cce090c032802b19d63b246a880931aca121c0128d5d1a7e096c7f3402b8056157c0e48c1f02aa224c2b041c983921262015c02b03931b246c6402b8056126460f8065006e067c046402b839200ac60f8d51004a35745d2806b1c4a230469f8d8504ce346407d8d71096a1b146b28d7f091a014c32c83271dc211ca0e4ccb5005612ec60f402b9126019427f8667048610445d28fed1a3200dc6a881f5004a35741b58307003e072424284c11ae2078c65a809b1a7e31dc12d802a839300dc6ce402583c2307c13d8d79004a072469540259a7e0d0c012827b1af2078460f84bf097a15742b085791a0a009c68c900d1aa2094443844bd84f635e40f08c1f065f09f41a9427b865e34640f08c1f04f612f46b8848506863594329802509e21fa46898f770a0e341465a83151a5607d46f28d3f118a31da278c32f1a32078460f827b097a35c41a18d6518be34fa197c27b03c2307c01287091b1215443b582e7065e407c714808b02890d0e0f08c1f0e6a12cc13d8d7883c30d0c0f08d78897703bc69f426784ce34fa24ec70d1b1112666b883c981f634fa1a9c3151a310d0e69f80f518ee0d0c27981b28687) (ReplayFast.packedGroup 6 0x98217acf6b041a01b4051809901c10b9e2cc8816839314ac0e442dd8bb238da16cc41b0df2395a16bc6f911210b1e2f18510854722fc29082a2857f0cfc1a642b384a2234a158c01b1ebd0abe358913284e3053479e425184a209c446642518b06094445088c70ba24282138c251114210ec414827109b60abc3948d5f21163b2c2328d7b007612b461042af905222ba14ec4d5002d09c639485ed105210ec6af86052116182427784631da222c43238ced0a8a362a128d08d04a222d2014c029002211842aa425d88f611f4307800308cd094613887251052094420d8c972192097464b829c84a31c9471d825084ef119c43042518bde1c94857882904a109c62f78725215e20a4157802b04a1094e392847b209609c2128c27704ba094c291881b04a220ba157c2a50e4a20a464b82af04ba094c2c0883084bb229c12e8826855f22ac1298832854b1c9483442a390ae094445f429d84a6166c406427b8aea09e6337833a82b30fe471380b1085202dc0ac425181a6094213bc3ff0802210a129c52304a509c6356871c84df184426c426b88360552134c41b0015099e2ea83f91c4e061c214426188b6433a12fc1770df23c7212ec51b04a5096e180839f1769095e1798ee284ab17c42ea860684a710ec21f91090b9e1e82128c43d087e17ac75281dc849f386400b424d816602e403380108487174c294422d8df215e210fc4d7005108362fa905a840f19bc4644203841a19f414441f981aa0ffc29085e30f1a3b4c43e83bf210a1f6a0fbc09903d907d614783cd060e0adc730803f002107ce3e6862483c710fc220874e83c310447c841c988aa175c09890b301263e3429c8537003e02cc0b68679099906ce1c0838506f62422083c5f1020e07a20d6c2dd013643520cdc5cf101106460088141028e02c48ad418b87f2074208ec18b023a236c08f8920823b046408e898c831725c4485811b15710026004884e830f00246f2416d8012387a0adc0091dcd05660048f8e80170024005415580123bda0a1c009172104460048c82821b00240ad4107801205b205fc009057d02be0048a888133002465d407380122fba02ec00918ad014e0048b7880a30024611404f80121aaa023c009181d00a60048b6a803f002459d401b8012290200bc0090c55004600f800980a20024008833d19f6002404c83468023002404c801700a2091c1db400983ea01440f9825700361b0c00b81f700120e541c78399101e011c4084009802e00240088051048e023401440479c560a9200bc051002e011c02789b8808f227c0fa805103e6005c12b801b054a0fc43619198802f006c02882470c3e185c00481f703e6005c04c805300ba1b0c36486831c5602bc05f8073097e13f4083886d008e227417b8c8b1922137c646410780360144123805d0d92187c36180af00a607cc0fb8e2b0012005c05f86170d0601cc25f84fd009e16e46334073815e014c0f981f7003601743618e2b013201cc0048017017e0144436882505ee1112039c04f00e502be02986170c5207e40f983f7025e2d6471e405d80a207d40f98d0a80a7014404c805300b9026600d842b043d024e27c85bb1f6901ce02881f503e6343468e824d182101ae2d681e880bb014412383b1067a33ec028405584ba30aa026c2531849006e02683470035014e16382f505d20c94440401b80a2091c30f861703ea07dc0f9801b00ba014c02a83b9076e0c8c5eb824f20920d447ac868309720d542bc405d80360144123861f03ee18a4029805507720cac1918bd7085a332c3808de880ab006c02881f503e6067c824405390fe014200dccf100a207d40f9904910fe093c6d58d9b048e187c30b801100361a0c0ac8485097237346e88c5b00be197c3d98d131eee11cc32e8d090abe37a40ce8f5c80a3014c028886303ea07dc0f9805505360fe416382b7064a22346a086b9227a3d8a02ac055064a461c192913d1082329202dc7af17b90156152829b058e0fc48cc8d41103a087a028c04d113e014440a8599065901460288143113d014644f805300a2218c0fa81f300aa0a0c41a804f1a1a350435e86c90d860c9469d8d351a72138c1994055906a0dcc02a885307ce07d40fb84230f4a38c437488bb111617ac0ee80cb20c901561f383ab06e6185c004862908461e9c3ab8e1d0b0e0454372819b119614d442a8559100e394c233814d0116068a029c017083617dc1928b5a80a3014c028889e80a70fec10f405187fe0c94446404f85f20b1a026d04f0549011e4368825015e2272021c5d10a5e1802018c3f511e100be2f88e8516b500ae3928e3a805307d40f984490fde0c5a013cb8b00861562012c02b1af200946ae84a11a7e00bc60f81b3004e34ac02e802f183e00946ae8029006203bc65a806b005635e43f58e7d16ee136c75881f5174a011c2b2832718ee346404d8dd3007e038420b8cbb1df2030c16c83f907be04440868c1903d1011e28b80271a5600bc60f80251aba00a401880ef196a01ac0158d790fd639f45bb895b0fd2344c0fa862f17462e9c6bf86bb1b0a19440238d65174233ac07a8c771ba6379403940478b962d44411850d0a1614cc07a84e8806301740158d79004a35747b98d85004e34ac0178c1f006235fc3878d51008e01340278cb51a0a0d647db4047805635e43848d890e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cca0ffc0b7002100060ff82010001049e0db839d04120c0447881ef1f6232fc1488127002103e63758ce281431b6c08a831a8087010c05080f9054629dc17b8a3d075a0f241768aa308160bdc51e83ad060a268c86587551c621c9c1e186b11652281c5aa862304622b8a151c04301f202841518aa305e20c4c51e43c99b262cca189c3f1062503e60508b0105e62a8c7428b011666028417d8a3d05e62a8c17c8a7700860abc57183fd07020f244d185c91f96468459080f90d3e281c890810c87930a3c00980cb1c523a6421f83d1163e4594503436b875a364a1acc41121110d561c08fca869b0bfc1bd834886270eb483b419b825e2292050c043014229dc1a6819b2146268c18984448337066c1a683550792268a1aac02b0699066e1a680a114ee1c947d2908d1652032c590851b033638ec4d1431388721a84054828d06b20c4c5038de116510c4e2198ac9107a1bb421c86a1237241340a6831315c50d360508b3306aa0dac4d185c914ee2ca41a68521078620240698a0686d7423c1aa4359819603447d28a0686ab2ccc58080a114ee010c22083591346432c3aa8e3106d6281c200835486d70d644d190cb0eae1e9c2e483e506d6202406590a91ed6058c571435987ca0d641b585f71c7e2ca40868ae30bc607341fe8b210b8e3b4a220c0a1069a028453b844106b30d6450344419546028453b80430bee38fc79e8fa521fa2b8c0a680cb15920e041fd90ff10c9028682784410056268c05083c98792423459043c9940e2c041f38e8515460ffc59a8b28814311045808725008606dc8268f451e7a3e9420d80c915c61bb4334814d005e219405083c9159107161f581c48883413c5998b010882112450385e508020a3c00980cb03ba38c43d287db089a44ac4d1444d940e1794423844d16411126594836b06be0fe422489a323062c8443e87cd221111461f38fc688831104580444f90d238c43ed85e5089b171c43b4441889a2c8471489a307ce2ccc2e48aa307fe10943d687c5088111365518b33089a268c05591090eb61d2c3718b28889b2ccc02183f9039e16445974449836e38a44d185c907ce2ca42f1887d1da61f8c1fe87af15c6109c726838b1591110643e8b28887f0afc086443d807606aa193c051074e398216ac67d064e438215fc3f922ad0a8e39388bc84cf1c9c85741e38dce34f2000c00103c5075e3588419051e0e9c7f9417f90fa1d8431141438bca1cec4344043878a24d40a18043088a14b417982ed05e22c0453b8a3d0e561a7c36786810b362c4a021c3c51d0a05fc49a83970086281c0bf8aa301a2099a021c1d7078a17c4551817f07fe050c49a852d04aa268c1f384250f4e1eac3ab874b20e62cbc0218b130ff62ca20ebc725078905fe58083c502fe2a8c50380d10e520a8a0bfc3c50666050a0acc15903ae1bb43b38e310e3a1e243d286a105a90566200837f029e075c3b387651c621e243cb87a5057d050e1e28143160205fc0a18b0102b224d41e28e85140e2a8c068839704cf0a9c2f58b2882b3050c58083c502b205fe179844482b324d40a18b011642056421e89a282b30f1449a8b2102862c041338aa302b23ecc53b817f1652032c0568ac90a360e243a6426784a2268c1ff8fa51e7a099c53b80ad17621eac3a5844082872c840a18a07078a103c39490a3134610fc74283c50e52281c49a8aa301a20bb41788a77147a0fc488e80e315c605f4650443f887e11167428aa2887f02ac21f8441a1e22ca221fc0d10e8e1d242ef8757077e21ca0a1cb21078a050c4d180ab0e5231e482380c487930fd41e4443d9e0a44220acc5d502b1078e0f1860c8003078c000442d882e06dc34f83f5051e2f047f98ea7017610b221dd01d1da2363a1afc28f082e06dc2fb88910d621ad41ef8e6f0db20d7c37e4437851e0fe420b81b717823a9c738842d809e392c73c442b8896139a16ac69505a90fee17983ff051a2f345b643c5878a2cca1edc2ff20b1014e06d805287a314842928b1887933a9c66543c58b3224d21b5c52116510d8e1bf8e7286b3100417c8bb10f4a38c41aace1516510d4e5e9892c86a30bcc5d840ed90ce03b407cc0eb01f245921a6c9a3154629dc36e8b2882ff0fdc24085d5178a04e40838eed02fe3d92083c413020e026c6cc41f580a207d21a3c40907420c121a1cb951dad0cce2e9852d167d0b9e39391468567100417591911da90a8e0718cb6840f0a3c72e41e38566161c15188b903c6032c10341e39f4a078a151c1e30836432417382b2840f0acc103843d087e0a8a18ac66f06650a8e29087c883c7215c0f183150565078e15981d503c60f1415141e38566161c10381af056617242f28347119a14d40f187dd0b2e22bc7da8342868f081c0d782b30bca172421f84410b561d7c08a91a7112a04dc1734343916a090445f43418be60f2c1e880090d121c8219fc64708c50cce7468483065f01b47b5425187fe2f9a103c251040e234a196c09f00210cae3938ed8864f02145b9807f00210c961c48401110d07b62fa804703d9081e103883686470f8c8544207840e0c5218bc0b30172004218ac591118d081e10385871199081e17383151766116c103816902be004429a85d9036a17cc2e0809f21710c562cb88ae840f2ecc09885f31e52416c10381a284c317640ba80470036) (q (ReplayFast.packedGroup 6 0x130629285211c3a045486b8b1a869314841c584c10eae1e9c88983c106922c92260c5cd1649110e1798442831702dc2908ac4816f13c4023818b098217240768515016e13d443e87dd0fc61d5c3d791091c3a1e2c191811521ae239c33f89e289eb1724076838b0b3223a433f89e507fa11c47e587a709ea27e205bc5c901da02dc43e87dd0fc61d5c3d78e1d0b9a1e2c191811511d6279c1c5883b16c60e9429445158b9203b41f389d910fa1f743f187570f5e442470e847113ae04544e990d713b641744718b6306e60e9441d89a8898325dc4ce83e3071613043d28e3121f62532260c323170a108c41d894107fe24e4157893c835b1e94718859121f625220c5c5570b9206b443e87e30f5e1f743ab9109031613c470e811521ae1304191825f15b1130623890cd1551062e2ab81ad0316172443e87e30f5e1f743ab85cd06460e2c889883b15c20ffc51d82af1541062e2ab81ad09e2011c7d280cb0b9221f43f187af0fb63a0c2f185f5090a062c0b284c10df236dc28a8578835b3e94562855709e212140c581ad04be0e2c56f83fd08e23f2c3d38b1b09eb1d5c42490d6835b17d437384f50df23b646db86b10d7a1b040d686ff074a0bcc17d8a1689eb2c941a68ade831713d40c590cd0d8e159a2abc0471f4a032c278855904be14d42ab854d0bc612142ae856509d2159c67f846d0a22133c26884f9132d159e0c5812707661b243608d4b1a5e35246a6862d05e60bec34286511ffa19da2b2cfa5019613d4064851519fd15763e787af064625fa2acc0470b2226822abc04712ed0b1e23682c68aa31a84891454d808e267228ac6a108da1452278c4f10a8d0b5e2f982d68a8f165c57744f1808e13c429d84010b2e262c4b88e151c66444a278c4f10a8b165c4fb453f8b2e27d229dc5c901d914e62e489868a67122c6b34529936246ec51a452381a22a3a278c4f10a42149c58644f189e214d402385f90a4609ec7d245238a6a17d40db84f503161b1c29886c11e7a175c5f885c10de213ac2ab915d057113fe23080bb09f913c60238d8109e106b627481650bea1be46db8bb506da0f340d644f1a19a13c213dc1650bea09ec791418ba19a062a27bc03f1df113d686683b3024e354a278c6e7028a0ecc0938ce31a9e16642a28930898325dc2388aac893b02ec89088b288f306e45e54445807601140d14437898202d4008437b87562f0a198c28f1e9d0c36200911284d71a0436787150d9906ce1fc8428832317948b1418b824e0ecc6a340bd81461362023c5f307f2011c2ec8b75031602f45d981311e42137422c81d30162057c794905b1e1e11e424e412789fe049a0c5c0470bb206cc0c580b107f204a45e98b750852064471481b50be614d42e084d91d9e188430882931b6e0c3437283df0832038c2a9846708f215d42b983650e2e34b42918cb71b0e0b3427f837a83670fe42f9826b008d049e0d984f0808f0fe471480471b020c9c0938b1f01c60cc4222887d086e17ec23ec52508f910de2f280b686631b9c58f85f308821264277844900d6034c66b8db703371b0476c412787f2011c6c083271c522c7c12d812706e6066c0358533135646ec8b280d1072a285a093c04704b60fe46c083271c522c7c03583310f4a1eb471887c50a7221f405bc59113fd01ae22084991e1214a2023ce29163e246c21b8127123613dc274841b123638a458f85f307f206d424185e30a4221f43ed8e8309ea0a3c7308013016e011c065809900d614ec5e58575099e46a227acb1f090621f43f187af084e0bcc2c88aa0824f246c7148b1f024e10de29f916a824f10dc093848310fa1f8c3d784f5084e16442cc82f3120511163ed84451c6214e229fd1bb090511163f187af13a20ffc1798445084914e643491bb153d066e097820903360c4c0f78e2b0c823cb2299c5210a4a0e0456b437b95060dec53d452990d22a3c3118a8289ff06cc27f45239db214361d98d52866304bc7148b1f07f2143410483ab033607bc1988f2d0c820ada286c83b084e0bcc4d691bb142d142e653850781e634ba282ca9f01a6274227fc3970716241a27bcd81072e0e2c48941ad87b206b415d44f5872e0e0448c4127883617cc1fc8db70df22cf409381771c4a0dc2279c525163513c648a8391154d13be78c8ab289d3106c34b869d02b6002435c8bf089c71aa43454385870a288a26ec4dd176512761fc812f1fe21272270c5af1fe90b76867835705b9137e1ce900289bb41b4790437186020dc2260c4c10021007670588ad003a3802023c0b1008d07de20b81f689ab117c8d744c191aa3ba225ec5270a4214945824047816e011a25dc5f501b2026429d9030841702dc10582b88973444c56244a58fc61ebc889415f82d2057a24ec1d303ff02c40ff44998b222bda241c5990b2224a223ec591162d11ce0339130889b0a3c15a416f8bea105c71c81e902de0262224c5210a4a2bc2222c3e313bd11062c889ee88670e0c82c4327851e17cc20c86b111221bc437a832682bf057c008412182be04840d243d1802205b485840a5816202942d8818a879301b4008431b8b222bfa189c3f910b1051e81a8f2880ab01546ca400f801e000c0a34311852a006a182c92d165a24ca151c0d3054d087e0558e212211024e80a84f90126467c10f42018efe0f8c1ff828d0622) (ReplayFast.packedGroup 6 0x29521ebc92b0b8e178c12087e30f5e0d4447e405b87fe171c2f1805b04810ede1778bce86a30ffc1a8405b80b61f8a1bec59912390db605682ed21e10c9e2fa8db7167a1a84193436587ca3d2a193c0cb05690c2e22d80488613171c16342d38b3224aa163c599124d03d607a8c1285070a0c1438039011d031e14780c6858b413c00442c387e241e211aceb316f60ada119c235051e09b4119844d177e07fc1858050857b0b0c30a42b58bc6415a0fac4091d8d031e11c81f5018e0f7a0b8c28f07e205c2149c02111061a345a941f5861208ec0fa423d84723182116cb41047a05ac116426b8be636da12cc12903fd08fe29a8215041a023a10ac03b006e1552106c06300ce416a0fbc5c9016d07b6799903506d903be6598d3d01de30720b8ce7709ee0ada00ac0d102e1001e00a8007227607b20ebd0090ae505e614783f120c239da0b8c0d3153d03b67e88e4481d703544ff40a581a2035447440a18576191415a40598522029200bc4ad0942310a004c01700b202840b8869f0012075c0764009814205c421685f50d3e005c1fa80eb1f4a106c0048215205a3bf20b8c01700b20b4c0fc80ec825714cc6bd40f381ae0642076c0e3008f082465b40178142011c00b8bc10be6224411f828f07ea0c9c28a801280d717d40b281f6802f03b4050806b026e14d402c825b002e038c10480f31f6a0dec224823d04b2328c36486c1194a32bc65882c5142903ce2fc80a101da01ac00b805901e60964095853081e714842938ae880d7011c8bf80ed0142096c02c806b02e20832076c0a104d603b409580f281db028413580470bf2016422485f3041a038c10482590d921b042988caf1b6e05e407683b71d7909ae02c891a84b3038c65682098412148c4f6420981a603544e441f98be642ba0d6c13721ad05c62f9869f07ea3e9420d8f3d227601a4879908303f103b637a86f100a20fd41048681056e3a7c149815a81d70a4c16d405981420fd4076805902e20c9c05080ed00b205c407180f30bae14d42f9812b175232dc2e084eb18f203ac6a0412b8be61a7c2eb853507ea1b24360812b0e4608fc10a86e10c9904ae1ea83d71ca20aea079c1710142038c0958d73196e03cc6a0412b8d3e13fc2f98535045608fc1098437035a04ac7da423f8e2a0b1a115c6e109a9084e29a857300e23ca20d6c5d70a6a10dc7f8812b08f2023c74784ed01ed05c605085d70a6a06dc2fa842d0b82135c688405981420fd41698327008e0b4c05080ed02e2038c10991830be6016437886f50df2014411581ad05e6350417986c90d8208fc82d83651ec506b612c853b035909664e389cb127a0ff41aa423f896e3a2c76e82591056285c8dd89a6845735cc656826b1ad61c5411f8d6d1a461a1432d8057059a1a943fe877d04560bec69a417185a6038c02380a101da14d42f980590ae605c425b8179184232dc0778d4082e3011c169821302e235ca109c5210a4a27e429d899082f314d42f985731e5201c436386c1096e12bc6db872317ee0f547158213018200540bc813722e239020b8c0ed0a6a17cc2b98f2900e2011c16980a100b2038c1fa8b9b057a36dc47881710d7a23546498eda857b01c415e837b1a6a0bcc17d89ad0a76254215ecf2b02f200540608eda80b317cc071855f0bf214c425e82bd195a0df437886f50e2a01446b68d6b0d0a108c6b0865900b2143c35144239d5640d47e880f686fb14d40128f290ae640243818d6885a702841fa8047036e155c050804704190af62fc8531097a35ca106c5f507ea3e9420d84e9227643cc77c902d03f3235415d40178a6a3c8c0b2820d0cde3fc41fa8fa509d21bc4879806d1dfa235417a821509c6005a0d6d1bb12d103b605083f503f20c9c0fc81ad0b9203b41f382bd088616444e642bd83f206b42e480ed0f5a1f14156c87d140507e60d685c901420fd402385f9036e07e443e87dd0eae466c05382ad051e105c753842d1782398422686971042177410984ba855b06b41f385c903f221f43f187af0fba1d5c70e81152336029c050844309d2433415682bd05f642a450942bd8886109421383fd06e60af44228209142507e60db80a107ea011c0fc828f082e10b429441f9835a0f9c0508fa5219a032c0fc842309d217243d287a70eae466c05382ad0b221e0c54d8adb146a0bcc112837d21fe0b4a211c42508460bcc1c08a8683f30ff41ff8a86835b02841fa80470a9a13d40fc869f09820a3c15b8209035a211449c859f237513068bf887d2376130449e41f989ea153405080470bea10b48bf887d0fc61ebc4b682f303f2109c3508db709e113d62a68047231e46ec4a6804701420fd40db84f50aaf0a3c20b852997823a9c02782e50a2b13a484844f58a9a011c8c7887d0fc61ebc0508fa509d243cc77c82ad108a255a278c38112fd13063ed8e3110d2253224cc52513210f062c889988693165c2c8898c858f1a640ad40b78b2e263a050c4f1069202dc05083c1058e172443e87dd0eae18948d3811521ae2bd21e0c0a115f50d2605b80a109320b1c2e4887d0fba1d5c2e68afe858f011c05089868317032c163820c816f2acc050c047016e14844ce85c9014203b450140a1808e13c405b8521133a062c1a4838b09821d643ab87910f4e0c8c88983c109ea05cc05090d689eb1494290825f15ad))) (q (q (ReplayFast.packedGroup 6 0x35c1a8c5971619035e06b8ed522ca38c428e87a506a229921bec37d1daa0ef62c88b2486fb38c43d28351056b164453a41b18362168c2e4899d12fe0ef44b242b39f7e09061eb82b317a6090476a899d031e24aa120ce310f4a0d44120818f11f90ace15a82b309050bae18d837d035a151a0fbc1db0062281c8b489f303ee06b45ac83d707760ffc637853f08460bac2cb89ba8847178c769851d13ed0eee2e4894c83ef175c29a8423045614ac0b984550dbe430c0fb431f8b2227020edc1db1501093e127918483b7076c733831e865b04cc0d5431f83b600c44e88a930b0e165c2c88aa3152a2a84127853b12d9093e2f98535035a3fc40da85d9027a42cc162831f0b82116c19641f7803e093a018c03103ee326c54041f7806207dc549414b8c3641aa018c031209e15ea018c0310296159c0fb8575170e0d4a0a5c565006207dc2b483d7058a17dc1dd890911b217242f0814b0d42243c06a887d0fb63a0c6d9842d1f5e2434267890b0d3e13e449643bb877615922bdc03103ee2aca2b4c5691c520cd22b2c0310ace16642b24575949225bc36e8aae8ae7431c557456985ce24222b3c03103ee0b9c559456591ee236436e890e8a2743cc8da4315862a3ea45f840318932326c018442d8a42035428940af88363262018c1f70bee106c0db8f3d085a2d6c57d80af058a00c2057cf3d036e02bc72f88f107ee1592057c41b0bee40b400480af0acb261c36e8a5e8ab3149c862439d866a244a1b8c58712690b6620d8b3d04d60b6437c817706e20e7471241f783ee2a040fb855d083617dc2ac909d03b515664b68a47218e2a7a0fbc1f7082a12662c38d81008510562cc8912878b17244bb43538b0e010a122c521093107de12290fd0aba091417983ff18de10943d387ad0eae1f141a9887d0b0e460c8bf8043035a07da1a9ca7321962672122c415048a0b141a942458bf209141e285e105e60ffc5e98599125623f449885210ab109160048bd3048915661f28558848b09147cd45598b8a3b4a20ac2f307fe06dc2ac8565058a10522b2cc6f0bf210943d687c50aca161c1e24565836e00242fa841b1f4a2d6c051910d22fe21f44ce45598ab215762c383d6882b106c2fb84151e7915661f385c905e60ffc212875d0f5a1f1443e859911f1155e7198b568a070bfc20187330a050a7637b86f3003e0a72014c5d7005115563938eea8aa31c9c35891ab0832025c77d83cf20ce3d3417044e9a1261d1436544d39b361d147e684d31bc64544817429d89fa3b1422f829c894f0f347cc4017894e005c27444a78936129c2548c448a9b337c0c68c088a6701142334201938608044ee4529a26e37fa182c1850609148e0a682230bcd14560af90be8a1f0c1c0929062860b163c182436387fa0d8a100c1fd136506fe3ab91a5037e168c10044798bd217ac5934439871610e2099c1230266004221cc395143d0706395843903821822052c0a51202034c470421f88121c9c358847910590396072904f043d13fe3958fac898317ac27f421f81ca24dc493908f0e561302072c9371d0a249c48e8937120a039447682f309ea237c10f892a81cb24140ea80e305e6039227fc6a11d2513de1e782951e15137e81591b488f7137c23d44f58e4a325a0bcceff074e40ac0bc43bd9daa035c3b483bc898313045ea44ed804a1c043818d7689d3381c2518c4e89bf365c26f44e3972e310226fc66b1e660b8a26ac3b31b89130605680ab11ad055e0be8156897b3854495415587f20552112d051044912ee1a88a6c89730e241f1841e896f049c1d98cfc895f0ba48824479a082025c1e7835b05c110b62fb841b1f0110565ad8031852200c472f43bb8b120f5a19ac0090b12010a17ec3bb10e5016e28c805a85a71c9c7d64195852a0652163c3d9079e0cd2004c009058d062e0c58f6a801314941628599001210b413384150bc60b4a0fdc2fd03f63c42216d0cd0b3210b447644379d9a41c4171442d801217942cc826705ae0b1429284158b8e17ec48e87e30f5e23f41f290a91231070e17c83e51f3906562088eee831f0f9c0ca81c3170a1d540c78ea2832b38741f381c3032a2e12133c5f304cd089620182251ce9002616380090a320b4a15ac5990b2223ea120c59911ad002600481da828702b48c5400980120ad417381430bc609043ed8e830be6052c06a85508287171c0a18a02856b10542fa8009193a032c16985e30482052c3ed86a10569105616280c50012038c3938c79196e035420a42b59d060ad2211c5970b32239220ac0ab015a257a1fac5990b2e1644490402f883600ba0e1c5c9038509062e38240870316ec1c042b58a320ad212cc3f904b10c4e1d5831287af0b1402142c986ea0b221dec3e507790ede2008b42870316c442f402d805a3492184c4171cf1002618480090a422c6a184c525001300240edc59912090026184837d001210042f285fb0fb638c40ed814d0fc61ebc8b280d707020edc1eb86f9082a12e426f8a3887af17942fd87db1c622d9c8b280d715bd0e061be800922ca035c49540098012166447643278702109a079c5e30bca27b202dc40701e50026163800906fa016c4828a9f0b8e178c12087db0fc63a0c3d78327148e2a2c1f28b3680b700241be83d705a6171c2f1805b04820f943ed87e31d061ebc19382f31c2e) (ReplayFast.packedGroup 6 0x4ce099898702ff2bec8638a5e8093009c0244133826605b629d8499036104ce099899d0a42034c656852b016d04ce6378499128e0eec00cc5210bc624ec17c8027127e21f476987e307fe0ff43d7893d128200640994167a1ae010a0a4c5c90b8e25120a1c401094904fe376822310f504f624c894c826724ec42e8938821b05240dc8f12810343d474740298bae170426b802880df07cc2fd40698716376a02dc02712ed01262b98a48804f0c3c02d8353004e012411580690a6a0eac09b806e804f009c040406f8bb201bc09e408183620d4c0348081027a08ac02483ab1766043402080c31e0604fa040c353026601a402481431c621e948c6822b0102059c2e484f082cf08ac02480690266050c71887db0802179409b85fb09f209120a1c22b08020eac2f281371c3607740a680cb1f3e0684042807f027e0042099c14300d20b6c099413f852a004a037c10d049d01a6013916906a601a41158049075601bc0868b1e80df012411583ab02ce01bc20085e500d2043411583ab07ca0be47698517160e1a04108808b08d6083c893406f80d208ac0248e2f21de020409f887d0fb638c4037416781ae050e0248e2f14bd04367f8812f07ee36e42ed81d301660c5c06dc15f01b5035e06b91bb0481036e03f81a681af171453a408188220432034c0d722fe08ac03480db0b0e0204021840b021a05b206dc5870086035c115825b01b504fe1338afa81af009c18f80d72345043611888c281030cd429d859112c101260348bd300d2020409f810d026601242c380430bca08ac0a180b702ce06b48c14143a18a149c0a14167933a05fc4bf4143a18e43145868525035a2c6a099c22b026e0d4c1408539026504fe1158069026e020409f81430092059c2e4896482cf29cc0bf8a54828708ac29c858700860a040c1413f804e2712091c87d137d01a60408069004e08ac091814322d242548c9813e81b716448bf80db1649048e0b385870245036e06d90c7080a25f20b6c16d080a036c120416d8b22294a024c22b009201a20b3c16722fe020409f8afd04b608aa0b3c081004e08ac84a8440828704bc1fb8301073e0872024c3a907de0122091c267008501261808049043902060918bd302ce08ac091812f07ee01a42c380431fe2050c2e185c5163e074c18b859701022c420a1c22b1fe217940a1840101b60ad41f2881f237a1e942938e3103ba032c23e910f02da2c320b3c12317a6009c8b4414385f62842091cc6f021a100429d8123084a1e9471890fb1339048e17d82f9129d02fe0a18fab137901a61158069073e0ea41b98027024604bc7248fbf17a6068c2e1814d22d2059c05f84490bf9059e2f283b707ca0ad2091c22b00d20e7c1d48373021a17940918137034605340b38539030604ce0998979218e2b320c1ca5102fe29620b3cc6f076d048e086822b00d20e7c1d4837322fe048c09fc0bf0267101406d8afa824745fc2f28c6f231a0edc3d3814d0eae068c08a8e1d23760f02086c0270361036e29080d3032102fe2c88ace80df188c569406b808241b2024c30102ce0124099406980d608ac0d581a9004e1ac4091841900d204cc0c182950be61b5c1708671112101a6034806e80d708ac12d8352809306ec0ca40279f4a08ac0138e4f0bee105c8a980d90266012416c806b010a00e428e4049804e393c11580d902660fd42fb841722a601243f980850c2602fc04c83710a7a3a0437e82c70d6901260138e4f0456036409983f50bee105c8a980490c260a7c19b81ef0da61462024d0550455009e115853f004e0fdc84b81cf1b0204bc1fa810d0356184c01f83ab1d02151a013cfa504560cb41d580d901b604cc02490e50132009c1a9813f0a6a0314185827a804f0ca4013404981b608ac06c8133065a0eac1fa853f06a601ac37886f5042e012479c854680930cb4115835300d60b6c1fa86f10dea085c8bf80db01b204cc1d583730a7e01241a48aeb1bb60ad2024c3f50dea391c22b80c5009211742114217882e06dc190831d042e32e22a3d1771cb90cb61158fa501b2036c196453f8602058c1cf81671ed606ac06c81328a3b07bc72e45198d6a1bf21fac5f7112101ae7f8806a86e3439405f801100fe437a09fd0e5027e01aa122c525048a148476f8a66866b164452d42dba12a08ae11583350013161c0048934845716641b883f5061e016c29a822b0d6217cc76686f10dea056c1ee82da87eb0c3c02d892d07ea14ac35885f31d9a1bc437a801f0d661b3433d815a89f31ac42eb85f31d9a1bc437a801f0d66056c370845f1d0d138e2e289308847106438a86f1084512ee77291588907138c5cb88a9109510b67548f7488470f7436b437d80722782032c06501190dee2fb8da880e301c418a413f8a6a04fa175c5c911bd0ace290892a80b7161c02d41f785da3c5a0d8c1b11389016e84f805a8363253406bd0c71405016e0d881db0062035c50385c700b62ca206bc1b101ae2c820d8c1b103b6113c0fb42418b2229ba0fbc1b103ee035c1eb81db048238c476a8b1a84831e9425d41f781ae45bc0d88af503b6016c57d41b18062076c06b81b113fa28341ff800903ee25341f38b83138a165c4fb837b140626d42f1851905de3b4a0fbc00916b245a20d8c03113e5035e02181db03ee0bac120825b05660f5c0d8837d035a)) (q (ReplayFast.packedGroup 6 0x1b9c27780b4830705ec21f83f9020a010c0da83310be60b5c35888910f0a3ad20bdc161026b04140218d8101c605ec0bf40c780022b2c5728b2b018e04d20bfc001141105ee000817b2232059c17980d1054e17ac595417b800219fc89b86e7154a05e61798c7282cf000455241058002059c856810482cf0054742816702e700045654167a11e059a0b6c6b1083208c41d281e106d20b8437b829505aa0f720b3c001002a059c21f8b0307ea29e482a8f3d0dda0be4572814d10c9059e0008a09160610041f1838b228a2caa00ac02b002905860008b02802b00540aec0011596049e000810482230f2c776401580560004552802b002a044400083e3083a0c3c82a8f3d15ca44640a686ef0fa61e5c3d482568223044400a407d890a01f2088c0011e7a3e9458181610222160c59840c78f4a38c487d40b5841232ca04cc00101a6034454e401580560004552802b002901a617983ff1cda2fa200ac001002a0ffc1f18a0905e62fa471887a5222d0056034908f0002038c2af8b0313e6175400a8f690e4a14bc577825308de3352034d08f15f5013e0008af8806306dc208828f07e239dc1ef80bb016a0c1c04c823d0021009e8998e6f00120e9c11c823b000a11340508fd880330a3c2088ec7009e002614784111d8e39bc11d80c700a20ada000c0010aba009a000c00100121052000c019058a0024000803106be0f8421f83c502da2b1443e87e30f5e21148548a21055e2ab2000c00913be05b40348167001200042f2840102ba010c1eb82d71e3e049c8b080d315890576004853b02ba100452789130aae20e20aec009073a211c4bb4069801200040ed816d00d23c7c22187a51c6221a44ef40698012076c0b6816702ba01a20b6c00900022aca0aec00902b9059e2ae801882bb38a44ef844f158101a648989df031e25da004c5990aba05740008019123a0e2c47e806905f2109c3d287ad1d061f1400485f7036a0acc495858710fa010c2cb85a109c6062c492910d09ae09820aec00100322474476830d0f4a38c4000891d080212f2034c01911be000400c82eb123a01a447e4109851e05e2079c0f30a090006847800081e703540688a0280031c9c07981091c8e0324350858700860f5c76c8599000200c2084cfad003103ce08487270d62413c00c81f9081e3bec10f80971a82248c6c383cf01e60ed424282e118f21a041368d7b1756346a084c72701c6042465b85990149042682780188003246448288df000223f2075c0eb1399033e71181c4819b018c0bd400188060bfc1f581af219602a414682ed0eaa1d6c81f87830f0216a4388871303ee0b4415480cb019a033c0f882271ed600040a68108827b089409e414387c60e1c17d841e827b0ddc1ed413587c6442a099c00508c904960af90a70021048e0b281a2822f0f8c177907a81af100420f40b787c6048a040c5e508f1016e0ed8a7e8093176416e402987f208ca00cc0290266006424c8b8d00b6020405b802712ca27140248a4e816f00a402d8a6c810317242e3895c80b7016c2e481330052009c08b80b70fba1d5c5278455234e071408a80a701ae2fcc3208080816f172405b41178b2e00a453240b790fa29ca02dc029003204cc5c68964805300a402d81170bca431c27990c48053009c09980b700322e34049869b01ae049409a8587008614d40b98f0f0dca43e438285f30051035e5f98fb50a6e1b9205bc0b701ae431c58640d7822e17942ac80b7803204cc5c680b680b70064852801902662e34013805b0e4e15444ab896d03fa035a02dc01902662e3402d41178032126401387272072154408b4133856a006484785911342431c5924117936a045c4e880d785d2134a00cc13314be00640da813d0bb2050c2f280d70b8e02b429285fb0fba1e7c2c380430a6a2ecc22584e7099e2dfa0a1c499026627ca09ec1330635035e09980d715e904ce0b381330bca171c09e814310ed04f62e38133027a05720b3c133080204f406b80271496444c3d28e311c2a299a0aec02723762932099c133027b04f40e1813d0b8e0d4c00c8499004e277c17c80ad0a4a0e2c21387a70f5a1e7c3e285fb22d216942158bb2827b035c24c802713fa1794560838b05f20a9c0698b1a82470ff4210411793be07f44da40d781ae0064013813d022e05240914117803204f406b804302ba07242c2811715d10576021857f232621f457b413d81ae12643ed8e3106a604f44f941498be606d47908bb3221a11841ab84d70a2904f62f290c115f6188c54982d715a5048e8c9887d15f5045e43e91930b0a072457740d78032045c06b81c9024504ce24c89c48247165c53240d7822e126406b8123004e1f6c3f18e310f5e271420090fb0265048e4e085c5024504ce8898a4c822f006408b881f0f4a38c4099813121f60d442c381668267045c40f87a51c6243ec1de4117803212642c88a0503921512079c3cb022d006600c817f130e00660b6801880df057428740198032032c013813d0bca10040ee8e310f4a444c4bb40498bca14940374019893204cc00c844901e605242e485fb0fba1d5c85e80490c4a295a0a4c0c512b2250c4c18981015a131200cc1330932006429d85c9017e466c3ab87dd055900660138019029226444b9895f07c60be47ce4149a30646ea00cc499128e24ec0a483e50031) (ReplayFast.packedGroup 6 0x5fc3ff83b31b4a2f245e382b51b7d0b6e360826b05b3163c02142d584f6058416a802b01390b562e78dda85a302b4054818e85930a6c15f80a9131109de16482768597196c7bd42c990c201148d642c79f0a1812162c37f071208ca02dc05b05e607ba0f8c20105e6052208dc11b03e10afe05580ad12c90a7e176829e80ab01546d542398a8608e215ac2cb207d0ace0c080ab02f5064e1cb8384803b0acc00e88ad095506262a6819303123032159c01d0566127c2438c4a856731142498e02855b1384792418787ee120405a8fa5030e3cf2153c14f016e0b243d285a71a510a8e716906e853f0bc40d8428d85fe046418c428184da078213dc12702c20e2c0b941bf85e60f9c0d780a9037e05ca136c39702c1099e25f803b08d108e625087b10fa208e2132c5631ac500060008fe484c300044cf40e58002039212bc001226d093e0008e54849b00047bf424580021f5a121c0011cfd09060008a44847b00044e7423b80022c8a11cc0010b3908ce0008aaa845b0004568422b80022b92113c00116390896000892e843b0004598421980022cca10bc0011295084600089fa841f00044ee4209800227c2100c00115e507fe0008aec83ef000455f41f3800224420f8c001158d07be0008ab083cf000448b41e3800223720f0c001126d076e0008a78839f00044e141cd800229c20e4c00114d507160008a5c8387000447941bb8002287a0dcc001143106c60008a0e835700044d9419f800228a20cac001147d06460008984831f00044ca418b800225d20c0c00112a905ee0008a3282f3000459541698002266a0afc00115b905660008a368293000454c4135800225aa098c001152104be0008a00825b0004561412586fe053c20082f301a20562090c98701562bd2010c69d22810066346869d00420062089c7251db104462ea8e49005503d62f68242801717c46cc8bbd001503be69780f518d1036e1e58fd481871a7c89040b1831604141d58313025e010c1819097057e02c406d81fe816b17545e2409d8002269203fc1050086079c08890c8805700ac016406b8bd60a8a024c049171e37dc3838e0c80931b6c3808b8f0e1a37e2016c105008600b4024806b038a3c845d9863b097e1cd4280812080d700040168049020a010c35e826b223201ac03f812102f101fe13f83b080d7041402180490be602740ca4049820a010c024807f00d6071203fc049005a041402186c90d7a01fc0dd8f2080ff00043739137031d012601681050086012409881ab034605ac34083b08093000489b86e71b160414021802d0d7a1a0413583b1035604c40c8402d820a010c024802d018606740cf807f0bb23c8429a81cf21722ecc10a83cd0c8e0d5c2338113049a15e203fc04901860674016818b020a010c05a83b1010a01fc13980ef035a1ac420c82e107b20a5409240ef800244dc0f140b584d61be435681b080d704c479090b9176602d403540c3805a041402180c31e4242e45d9814900d5030e000802d03161b9c89b81dd03b6058417c8a78816b07340d18f930166057a016c105008600b405a85d90a6a073c5d98459068102d600091370dce362c016c0490316041402181b50be602740168f2121722ecc0e4845b0a92027c061409d833a067c04583b105ae1be411684e1094e10a2016c001031601241b981050086360489b809d0dce0ec4123802d029a17cc05a8b8902f622442b884cb02c206040bf83b70b7a3a5a05ac001009204140219137013a1b9c1d88247005a17cc2648571112202d2016c18b030a068c096802c816b04140218d8101c604d405a402d890a340c60e8d77005a2e2468b863111461c0c1b780250fda1c5433b86511b0500b66bb8485099a356c36386c10a5635f46c180ef1e0600b463a409d800244dc37381050086062c16b81ad1a79012608280430372012404e81218bb204c429a90b9042a137409081a502d20c5a04ec001013a1b9c89b81c30e1e383a024c1b90116027402441c5800244dc8a441b9800202740828043035206ac0b581312232070a04ec105008617cc04e81950372176429a81c48373000408280430be602740ca86e7226e06e488c81dd1bee2e3c24a90351be906e60b586f91d3906560828043036a021c045812107a2064479090b91766027c2a44191800206440bcc6e7226e353a04ec09d026206aa04ec001013a04140218d8103161b9c89b81792232353a0bcc001226e1b9c16b819501c605e4144409d80020414021818b036a061424281a9024206ac0b4816b025a04c400891190dce44dc61f8df703722e3c64a871706c202720eec0011629076e6ef84ad1875074e0008f14838700040e141c5842a052426e40498002062c082804303f2012479091370329070e3738528809317cc0da86e70bb204c429a8bb3009211640e4854906823a5476781d2837717cc0da86e70c7604c45d985490e460f2c1c041b98372091c13282191b3d06e65d6836f0fda2e3c38a8dfb0ca240a47808d9f171237b20d8c47f0af106b60008f40834f000410041a180023a6c52e41958322282c6e04191800210e4558838f145105e60008b890dce44dc0bc8dc11876372c88c8191093e09ac3608dd882f300044db819502f23cea0cac001220d06460008aed07162aea0c7cd6f183a03ec69e418ba09e060e0158182816b)))) (q (q (ReplayFast.packedGroup 6 0x1d5471885eb1dae2b5476a8115073629f210dc1150eaa38c455b8b0b17a20e6c56a420783ba422c0fe81ff8b2a2c420e9c1c103b904768b6811c8383071c19984ff03a607020fec1dd03f2039419981f911ca1d5471881fc822b04540fc89250b1e2c4a08ac1dd0e520c3c0ff81f9038e05140ee811519d907fe84581dc83fb07740fc8e85123e3b5447f41f983f21c9c3058a6483f3071c4c783ed053607746c983ad07460ea456a81f9143a07f40ee8727038e263c2f68b8716de275455a8ab7080a2cd20fcc1dd1b260e8c56a83a9075a071c4c7829b0e4e07e41a681fd21162c420fec5ef107a103c74290430c26198c10d41f987462b541d681dd0e4e071c4c781f9069a28b20fcd0d3211626bc6ab8a2e838f423c08881ff211a0774088908f15ce07e45468ae90a3613442f788750e4a13d439084c113d504963c38d2e8223077484681dd03fa263c08884f513ed044620e81dd03fa263c08880e5072e07e40e380430e4a2a545ab87670f1207742f7840105e60344092806915aa0efc5b48626838f03940fc81dd0e4a071c54a41fd83f22c241288a9483f33a140ee411d823a383c3818e12823b1c243808e10822b04547ca811c83c70afc4c980a914d106260c480e483bf16dc302411f823e0e4c1c681ee823f067c1c481ba8237046c0f181f3023e089208dc2610236062a0e9c2c90961071e76c812515a9060e8568182837f119c437846482b30cf41608485048e1a041188c7118ca195411487770fd240a47808c63171231aa09fc1a701a6056409681fd039904f687d816881ab06041788134818f031c0f783e70315031e1f183eb0321030e0d590fb02b102de04c823d01aa04ba057c0af03c204f40e3815d04f6058411580c702fe0584187802b013a0d3410e81d3016e1e9c3ab91090476077c0ee87ab0e961e943c982ff07fa09ec2fb81790a3e030c0ed80a9037e04040b380cb0d6210da061c161061e00ac04e834d043a074c05b87a70eae442411d81df0bee106c0ee81b7018604fc2c5821902ca001c17a910c83bf14ac045911a827f106c14783f50d6204fa0e9c16105fe0ff413d82f905e6076c0b38417051e0c8c35887a505c21e4c111834b0dda0fd2063c22b061e355c10c85f303a6076c06382f302ce106444886b1051e04fe09f82e0818f0c3c06341d385f2031a0e3c13d015e42940f0413d815e07840e38e67015e07840b9822b05fe071c0ca838302f2413c0ed83e903fa04f410c81050dde027405481d302ce0f0c0ef817e83a710cc25787810f3104f620787270be607e484c871f02ce1a84376813c838f0654115838302c20bec0e381db024e0ec40e980c702fd074e0ca82070456059c3ff8fdc838f0a6c0ca822b0706049c0b9802b076207f404e80a9229d04c602780d5026106860e981a0835f0314633815f857e0b440e440af815e057c0bf8127045606141d98161024e05cc1f18b3704e205843d2879307fa402c3768c2d07ea059c1798dc2815f1c9c0af817f04563eb40ed80af02e60de4173809d07d604640d783c301923d147d28f3d02ce1a8437680cb029a100c281900b0b461e543cc87570f1e1e240e3828d05423c5a0afc15f046608ac0938173081e05e42f583430dda1c7c2f986ef043108ce151823281f306140de811901f108ce0af822d030a049c11983890a19057e0ea8727054608b412681270466204c3d28e3121f6057a151c161024e05cc1f182a2854f2d1c0bc42a386c617ac0bc42979c621e94186428b98220a8c6704249823202a46708f8b18cd01561d0805484870f0c0394153824e18940f740bb9d523aaa056d03b0289024e0498391071e070a049c1bb073207ca02ad079210e025a026c05520920924026407382c2007c0f0812702e6104404980bb03b6090c11882a702fe1ac484482b505160a5c167815305b602b411d869b00e60fd2153c127003e05840f080930176076c0b9832502f1090e093801f02c2078404980bb03b605cc1c48195077201dc0fe8c131f9a343a05dc17302c207841c482af1b75024e0b082f905f6076c1578194803f049c0b98161003e05fc13d809305f605b40ca409388020f8c20f806f8f4a38c487d8178803f0584358801f05f20bec0ed91330329007e0b08127005605cc13d86b1013a104421387a70f561d5c3a591090b9a08ec10e806f003e090c0ed9133051e0c240ca82e50176127406590150a2e459c0ee401f82c209ec213827b024e00ac04e81611bb6168414d81730f4e1d5c2e6821d221208ec3d28e8302f20fd416b8fa50dee1bcc02180cb003e0f1c04981dc82a70584187802b03c20e2417c84270f4e1dfc1f182a903fa0654155868d02c20e2435882db0a2e0ad43a6822b01960b8c15382230086054c2f342db8d9a1a042cd81dc859f058420b8e6f03b60be417083d905160274054812702e60ce40f083e505b608ac8a1819510ba07f416742db835e0ff405b837505fe46843d285a30f350a9e20b90130a460b8a143c6c1054e059c15a822b0a2e106414386ed0dde22442f98042856b145c0938173071244cc85d81db01960be4876874d00f202b40ee852b04750a1e0c2812702e60f8c20e822b07662cdc43d87ab04461d2c737828705c6076c03a80cb05f2040a153c6c1024e05cc1c4818507c6107416082f308861e9416d822b054e) (q (ReplayFast.packedGroup 6 0x1546088c671a8234dc011804b0d821b1c03e8d3b1a720dbc328862d0445003e0728e59018208b41bc81ee8013038c05b8ca4800f08ac117852b0a5e05b4072800f000e049c004841100220684070811f051e39bc74883a7205601941dc80ee802314bc295822f0456003c0038009024e44cc062815f02b100260b6812701ca016c0f8826b04da010c004813505e60642004c1270c4a1d547188009016e07640bf400997e23cf47d2835d21e603e2003c8050812049c00380090286042406a400982da0394827819505ee01dc0e781cd01fe0722003c16d052600240728007003100260a180d507e23bfc06c8008801f08ac117852f001e004409383f308120b9c39390770afa10c41ad84e9037238d402681948023049c1f982e70052038c0b3872720ee15f41ad82bc801f14bc295822b024e08bc149816d02de004401381a106b242ec1e78295029a40ac06f8f030bb2003c0e5402788220fe41478026802305b407281ad049e038c05b83f9196e01640b386c704c6082c11b801104d604a4182416f8a5e14ac117822b02da03840b790cd01ca0d6485d83cf00a60c12014c2e7081604241f982e70816111c14783a7005239dc3638ec083f7194431687b90fee07ea117c52f045e1ac4119904f037108ce297822f0d824444057422f8a5e1ac40b7c16105e6059a095c16f03410386095822f01c20682117ce85025704ac51582f1152508ae29780ae81f7351c07d8c1282e330540b88c4c845331440fc8c46844f07e460a4205840a33340fc8cd2840b05c40e08cce83cf305c0b88c14809345b40244025804a1c1c7e4416d82da02ba0dcc29f03720bdc120416d83ce0bb4102816d02cd08160f382ed05ee027c10f81b883cf027c82781da8287259417b8180813f02bc0b082f30285007e00f80ae80af027c02b41d78d62038a0cbc127005505be7428a0a82570bcc17d8a1a81ef0eac0ce40e983ae010a051c5d10a6a416c05185c0808b07fc022843c81c30a3c1218e5c80af13ac26c40418082038413f805681c3015c0ce809480af015c0f381d31b9e1b246e840579862065c02b40418cca01047a8847f01c2079c0888dc70d923732070cc2f0256015e0708c3280833434123827f04ea01046138057185e04ac619827f01c31b2461e405781c230cc0748f53186e4004602805718721af461e40578a12196c02b82cd101503a60708665067603da070d011096a1afc3628bf9180a30e461b82050fca015a020c27503ce038402086c91b4d010612380e10222079c02086c91b8d010668686650c7a1af436486c31bae3754342863501d2010423384db20023314347805681d33234074833b1989038608881e71b9a377480884b50f8d026e04d8dd302de0382112c60f08fd088e3f681fa831b304c0c68cfc8437038c60141c380f601b40e1420f8baa041481e8042840f138481e41ff844a358c0b88d58833b081c037819d04363d0c1118609008614b42b085ef041e174445b822503fe198c35f86270c2508960e081f91aa9088e392806e8437081c037819d0436083a10ed03d043716bc270903519c9083e2f790b48063034c0188caa81ff02ac069851b01fe1d1c3a48e310eae0bf470a4207905201ba0fec03b08ca077e2e88c7e825b16c40ef406f833a3cf41b9819d015e0e7c1d181fd0056031c03781ef041e0bec200812d083d01be05783a300de05820ffc2651a01050e00f816680df0674057839f074607f40bf840100de050a0fec1bb033e3cf40d58297018504f609e821683f7121433b4111894604420fcc4a1022101ee03d811083eb147c08841f3893e04420f3c4a9022107762c6811083af162c08841d3892e04420e0c495022106f62488110832f123c0884189891a04420bbc48b022105c6244811082a712b4088413ba212054a005c13b0015053614784f680bf197c02f405780ae0b2a00ac2c10029050631e826680bf017c23a822e8257126c08840c1858a0702058cf290a6a075a049c593022101e62f682c680db01e4088405581ca3c0c0588ef880a3068c0c44017802e1334088403f822204ac6af403188de044200cc0c502be319c0ca82f703b5001e0db83f10062006400381f500a2166c088858f008611dc37d401982ee0b62003c3f1000e01dc83c8194800f0a4400c840902ba04640938185000d00c60ae811902e200640db83f10812049c0c2803f00aa024c0a680310522001e2c78595008606f42fa8007167a43cc07080c1028201b40308bf520b602ac11341718b9e08ea049c15d0232065c3a987570c4a08ea02ac39102b900fe161817080630adc0fd83de803306dc1f8840902ba046409381bd030a0a3c02a81f5012600c400c803f02e301dc0ca4019851e1a7400c80d9104100fe14783f11cee0adc0b88ffb225a00fc1a78141181500c634f8030825b1e9471890fb025902ee20b8ea9017611ec19d9044838f3a14057419383260e641ca83831229064e0c988ee8383079c1ba81f2803b131c00e811082af120c08840a381460f2208ac59b022304540888aee822b07740e081d3022a071c4c78157175e173c584908d03b9055e0ab8abc83a707e4492415782ae07e40ff892482af055c1cd872903b9055e0ee872915aa27dc0fc908b02ae010a08ac1dd0e52074c0fe811513aa103c64c41fd840e077410d8e8503fa) (ReplayFast.packedGroup 6 0x6a41cf83a30d9200ac33f804b034617b467281570b761114086404b82d6068c0d4839f074600ac33f8e5b1f0e09aa023c15302223822018c3a50339009e0b586f9055a006633f806a802b3b44233805d0a9d002e1d18d928013002474280af0012001c16b80e880130024392800b03aa038c8478047001214b4392800b041e039400a811305b1005600580090a5a1c9410780e5211e07540038397002a083c0ea8bd32116010c0be8151096d0056072806d01c610ec0798c031952329c04a827f076632bc05a8177027211cc655400b83aa002407180070032094c0218031002a006402185e90012001c12981d501c614b428b8afb0802009c4c88a9707ce03441798069085e0d141b980a900ea01ec5338a3100160302013c01515f62a7c28b802680330054004852d0a2e044c00c8afb08022c6c013896906aa2a1a013c0d105e60d9c4ce40198012044c29685eb004e43ec71887a50032012c1798451064e25ea025c96708e22a1200cc02700121c942f780d30a2e43ec3b387370bd6448c35087210ec61d5c884874b080225b4179836d085e25940538018804f00545498015001214b457a8ed50ece1cdc3b1879f01a617ac00a80090a5a001c28b84d10a2213444c381210b9e03fc0c484e6803317bc39283cb07aa036c05086970d76056c38d401583aa0024071852d002a364c827836b018a06745fb4015801214b40728007022900260048015209e00b200ac009002338a400f40098132001c28b80af0012076c0b3821901020bb4203801103c20054013809c802301b4732400b8406001c75987e1190e0a22000c55500220004007800b0d6242ec1ac83cf00a500467d28161001e000413d905500522f4c0b382f307fe00643d5874b019601fc05c83fb0d422fc4025829b02ce0bcc1ff801900221eaa025c0cb001e002c12f829d009644ec053831701fa393c0368681099502e600780010bee104c0aa81da80ff145c003806d21d901c67228896801f01c4007904f02c1003e0578071001e076c0b08e7b04ae1b9c10f817f02f2034c0b380e305da3322038c0af00d610740008043020a01c2035c00f015e0cac76c82d7048a059c0bf817904f60bcc035400f815e43340078071860a00a2007c127001e0136015802d800202ba007c41b0e4e326417382570dce01340b68d3c8017002c093800e803b02540e18c12801f0b9c00580e1001e09ec6dd400f85ce00b2005c00f05ce002c7df802a8017003c2ed800b08521f5424080b304d1002e00785f1079607ac816800b01720c5c08381c72275002e007852d07ee003c7c983cb0be207a4085800b03d60f3c06185db05ce095400e90cd01ea0ebc0c98070801f0b9c00780c70306175403f40c7801e0b9c0cb400f801e049c0c3800f89ea0b9c072811f001d002e761854b0015007627e84fb0d863f8c216801c8187030c03188931cd2363a061c5f11eca07a403083cb2009016602c809c814b045405240c1980a33040c48cc2813f079c08881d31aa900ce019845280fb05c40e981111c0901ce299854f0c1e01740068eaa80e3304c6a381f31a850176308845f09b1016e1138c1a80ab3ab408e8eaa8013066c135400180e6000482a8001013e0022000c073050200040f090cd0b1e0862000c161024e0004063805502cd016608c815c80ab0a9c0bf404f82c20be40ed404d8dce046c0a2825719d1012e038832f062900a6072908d03c1009e054842e80470f2c3a8401f800e14c2008c74b02ce009c0ed400f81c236ea003c52f0a56001c0078011209e06ba008d08f001f003c29781270a56004401580e5023e001c6dd4019897205ca008c52f0a5608ec2978007001e14ac0088019003e02740938373018e27a200fc1270a2e067c100804f03de064401185cf015600a4067828f0196034c104841710320b7c357902103c90066297852b003e006410080ab03210066297852b047614bc295800f003e0acc09380c7000e02ac0c583870032085c09e84011cd90066297852b001e007c0938007015e0acc055818b070e057c053801900ba36f415c84e51fae36d2011c1c505aa080200fc52f024e003c003852b0a2e008c00f8029032205a40c7818b026a43c439c81168053049c014820103de04c42e780ce8053049c014874b0202032c7d280b680531d6c3d5813b03ee045c0a4401f8a5e007c0084023824e031c28b817b0376067c0c088730b9e1d540678e3101963e9406140118a5e049c00780070a56039408f8d2f001e14bc09383b8801f001c297852b001e06bc00880070a5e008c0cb827b024e1354297852b001e004413d816100e6076c0b383650f561d2c013c23b06da05e2011c011000e14bc13d8023024e00ac72c40238a5e0044340852b00460e94072828702c1008e008852f04f6001c697401184560d1c11583a1001e1a04003852f0a5603140af8c8f0e1e3222007d04f0a5e049c297827b0022003c0038019024a3cf200ccf450d822fc2008c00f0a56061404580110032009c87987ff00aa1a0412380071a8234dc6088d1d18ce1b1c011804b0caa34e403e862d0e85009e3408247000e0b0472386b10d8e34dc69d81fb1a710066045800f074a058c0d440119f4a003e003852f00120a3c009852f024e001c004852b0022003c6a086c1226500468158681048e001c29581850116))) (q (q (ReplayFast.packedGroup 6 0x5600783f3005610d41ea805f00ca00f404b800d000e002c01480e500da038c01480070016301c8a5827f08e608d466c8cd502ee3342006c00700160292001c00707f2007c0da80290016006c0188c211aa601c413f800d0006019c0d98015007d004e009800b0052039401380130056414a009c00913e6001c00580a50052001c00580e500da145c081874b0f562d72007c0f301c6002c01480e5000e003c0368b71180600147e18024801f00bc0538017001600a40038013012a00ec2338021001d00be071800b00520394003806d18a603b4601401781c6001c00982050016001c04a802901da038c36286c904fa0ae462e8029001d004e003800b00520394036821a801f002405f400b8132002a000c02f000204ca005c0e9009a01ac0058099001e0cfc7658031116e3b4409184650022037407980ac801f00c402e400b801600c404c800f0069002e0078099001611b40ff400f8152003c04c86c900263f0c04d807902ca066479c80090a822812009c09901521b2403e809901521b2404e86bf0d8a00a40078eaf2012004c7e8808f034606a431f8e5b07520eac15c8a0b0081003e0578137009614d42a98099009a003c31d80b0801f026400b80af0c3a22240074017815e04dc02585350aa6052c04c804d08fe3aac01c8017001a084c0148f0f04de15ba01cc03902a604445ef4039969607e45a240278056009c03f807b000e00240ee809301d600dc021400584ba013401c8077000a000c75588cf0c1e118c2a48074807301cc7684037809a012c75c403380b6054c0194035808e08a2019c03300b5007600e8dc9022230d2019c1111ab10066026804b047d002e026806b0032002c045808508ce1194112808c804b32a40fc8cae80330064005808b004a40d401a80f700661b9c27640358066022c02440338116013429a80830332051a012c0190016022c0ff401981521b247e18d668017006400580a8803301340318067193e16bc0188022801702cc00c819d030a014c04380370ad60694005802519ea33cc7e181f919ed00962af80250cea02442b882390e0637ba012c0250ae200cc6f540259a923f0c3648078801706740298037034a002c2b88fc30049002e0ce80370ad600e405980191aaa002c67780338a860024502400b806e339c0598019010e00d401b800b008a226c6aa863900b23484636824b0a86039c4a9877301561edc0194045833a021c02240919bd637c411c8cf480a7001c0484019809a012c0298535041a08540418019012102ce02680b300a608347e940b3816a02cc0ce8d44816b0504059870f1ac502ce01d806709660242057c535010502b666e870919b102a60188026809311fc81a8048811b187429a81990119000615280008147316400040a189ea000204ec20f0001026e10e8000813320a4000408f840e0002046c1df000102260fe800081073e9c00040818146000203fc12d000101ee2d9800080f301e40004077837e000203ac277000101be056800080d7368c000402f805e0002034c861000101967ca800080c346e4000405f8e5e000202ed08b000101666c7800080a73c9c000404f83d60002026c5ed0001012e2e8800080631c94000402d8be20002015c729000100a62968000804f182400040238c0a000200fc5d5000100760a981f9185d006e2f7800080271994799833b05c500467428000801f13240ab4001800200448278727012e003c00983a1015d004e0088efb0e4e025c00981b9043e0ed2009c01300520164093815d013a092414580770361003e0088727012e004c827800f024e05b41d681af00de156c68681a7027e002465282991d75004e84780118056049c0008011003a004c1d98273003610443588e348037004400d806100ce0074041801304fe00b400080b7195e329465581ad037a38a400f8cac80370074008801304e600ac09383b3005a0004007801b04b2374c01180b7035a3292011c5d900461eec1888428803700ac008800f000200b400d808f000e007400982730bb2074476d83cb079e447c071401b800a000c01a82b08027004c00e8011004e020c044800704f6006c653809b225d006e13d8027000e141c6a340138022006c007802d00560004014827b0086054467e80cd02520f3c25d8ca7002602da013c27b004e351c008802b000209ec26f850a804f002400dc27b005a0004104801b004e351c00f8e29039e0be46974027800207d4097401b805600a416c801d0d02001c093827b0fce3f2400d857106ae130a00dc02b024e09ec00e86810002003c7e487e70b6a001c6a38011010600b42ec80291e3604bc00d851b042202cc7c1401d8002003c13d802b005200b42ec8011024e0ee40bf8e2d003a009c021401d8abe14d410a808d220201940338063194e347c6a28cfd01a2034c0a7805e802300ac0008127005209ec00883b9003a304c00380771a8e03ec0dd819f035603c41f1840101ae1e947188f7d031900460158029022a00440158127000e1a0475d803104421b3400081d680630a2414283b3046208dc7834011802200ac014806d000e2e62008cc11009e2e64008802c8057049c0264001800202ba013c0cd02a233f200cc19917d9002e00c8ed9004e05ac2f685ff009600c40f68b6320b6339401b825b0b760434005802a80973b6401385ff02d6) (ReplayFast.packedGroup 3 0x52c30182bb23020a24095400f80063e8c1e980071d5606dc01480051e660034004800b22da00cc04a847305060df41d940018006003401480070002001c0ff400d80061afc36480c88013000c206802b086a0f3c014837b00c2025c005800700121afc8048ec92156144c8798f97013d0026001840d005610d41e78c9900520b4c1bd80070016031401681b701ca008c2d7804b00de0034004809303c500362898089017607fa004cbff038207e45fe800517f5000e0088013001200344db89ad000e002c01480e500da003c00a839700050056006800913e50036015800d000e002c01480e500da038c00a8095180d)) (q (ReplayFast.packedGroup 2 0x1864004400f800600b40db8029000e002c7b588510e6209e428990f3010215dc0878050800b00040038003036e00a4016856d02ea3dc47558619000a002605e80a3006e0152002c001000e000c0ba8eab0c3215b40db8029000a4334006800900163e8c1ea800f00960064057805d006e01a400e86c700ae) (ReplayFast.packedGroup 1 0xa9000e002c01480e500da000c0508029000e003400280011e8609740194005800600b40db8029000e0004007856d02ea3dc40028eab009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24442 : (runProg 6 (evenMask 217) (s24442,get4 s24442 0) p24442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24442 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R Z5287 u103 103),Z901,Z901⟩,⟨(R u29 Z1556 29),(R Z6730 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u108 108),Z7733,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z176,Z4378,Z176,Z176⟩,⟨(R Z1036 u88 88),(R (R Z5519 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,(R Z6959 u88 88),Z1815,Z1815⟩,(R u120 Z2673 120)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4971 u103 103),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1281 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z7301 u16 16) u80 80),Z1975,Z1975⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z563,Z5139,Z563,Z563⟩,⟨(R u60 Z1420 60),Z6150,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2244 44),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z4132,Z35,Z35⟩,⟨Z934,(R (R Z5350 u62 62) u126 126),Z934,Z934⟩,⟨(R Z1628 u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4547 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z5570 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u44 Z1832 44),(R Z7067 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2787⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨Z1344,(R (R Z5805 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u8 Z2039 8),(R (R Z7414 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z5176 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1444,(R (R Z6334 u16 16) u80 80),Z1444,Z1444⟩,⟨(R u45 Z2299 45),(R Z7556 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4198,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z5420,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6839,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1148,(R (R Z5623 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1863,(R Z7108 u88 88),Z1863,Z1863⟩,(R u120 Z2874 120)⟩,⟨⟨Z506,Z5061,Z506,Z506⟩,⟨Z1368,Z5974,Z1368,Z1368⟩,⟨(R u44 Z2150 44),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3357⟩,⟨⟨(R Z693 u16 16),Z5215,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z6426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7640 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4284 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,Z5464,Z1003,Z1003⟩,⟨Z1756,(R Z6931 u64 64),Z1756,Z1756⟩,(R u113 Z2602 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4923,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1196 u88 88),(R (R Z5691 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1937,Z1937⟩,Z2992⟩,⟨⟨Z543,Z5095,Z543,Z543⟩,⟨Z1402,Z6070,Z1402,Z1402⟩,⟨(R u44 Z2197 44),(R (R Z7453 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3460⟩,⟨⟨Z767,Z5247,Z767,Z767⟩,⟨Z1500,Z6550,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z7676 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R (R Z5305 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1580 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7758 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z183,(R Z4392 u103 103),Z183,Z183⟩,⟨(R Z1041 u88 88),Z5527,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1820 44),(R Z6971 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2719 113)⟩,⟨⟨Z429,Z4980,Z429,Z429⟩,⟨(R u93 Z1293 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,(R (R Z7342 u64 64) u88 88),Z1987,Z1987⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u44 Z569 44),Z5148,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1425,Z6182,Z1425,Z1425⟩,⟨(R u44 Z2249 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5368,Z958,Z958⟩,⟨(R (R Z1632 u16 16) u64 64),Z6807,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u8 Z261 8),(R Z4560 u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1116,Z5589,Z1116,Z1116⟩,⟨(R u44 Z1836 44),(R (R Z7072 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z492,(R Z5029 u103 103),Z492,Z492⟩,⟨Z1348,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1348,Z1348⟩,⟨Z2067,(R (R Z7419 u16 16) u80 80),Z2067,Z2067⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5195,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1451,Z1451⟩,⟨(R u45 Z2307 45),(R Z7572 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z4208,Z87,Z87⟩,⟨Z990,Z5432,Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6848,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z299 u72 72),(R (R Z4668 u62 62) u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1160,(R (R Z5641 u62 62) u126 126),Z1160,Z1160⟩,⟨(R Z1868 u108 108),(R Z7115 u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2883 120)⟩,⟨⟨Z510,Z5066,Z510,Z510⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨Z2170,(R (R Z7438 u16 16) u80 80),Z2170,Z2170⟩,Z3393⟩,⟨⟨Z714,Z5224,Z714,Z714⟩,⟨(R u29 Z1483 29),(R Z6451 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z7646 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1007,Z5474,Z1007,Z1007⟩,⟨Z1762,(R (R Z6935 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2612 113)⟩,⟨⟨(R u8 Z354 8),(R Z4929 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1202,(R Z5709 u103 103),Z1202,Z1202⟩,⟨Z1948,(R (R Z7199 u16 16) u80 80),Z1948,Z1948⟩,(R Z2997 u126 126)⟩,⟨⟨Z547,(R Z5107 u103 103),Z547,Z547⟩,⟨Z1408,Z6094,Z1408,Z1408⟩,⟨Z2207,(R (R Z7462 u16 16) u80 80),Z2207,Z2207⟩,Z3465⟩,⟨⟨(R Z773 u80 80),Z5253,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z6586,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z5325 u62 62) u126 126),Z924,Z924⟩,⟨(R u93 Z1590 93),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z7842 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4422,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R Z6977 u88 88),Z1824,Z1824⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R u65 Z446 65),Z4986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,(R (R Z5772 u62 62) u126 126),Z1315,Z1315⟩,⟨Z1999,(R (R Z7403 u16 16) u80 80),Z1999,Z1999⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z579,(R Z5157 u103 103),Z579,Z579⟩,⟨(R u60 Z1429 60),Z6210,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7490,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R Z5382 u103 103),Z967,Z967⟩,⟨(R Z1654 u88 88),(R Z6820 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2526 49)⟩,⟨⟨Z281,Z4595,Z281,Z281⟩,⟨Z1139,Z5603,Z1139,Z1139⟩,⟨Z1847,(R (R Z7078 u16 16) u80 80),Z1847,Z1847⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z498,(R (R Z5040 u62 62) u126 126),Z498,Z498⟩,⟨Z1354,(R (R Z5845 u62 62) u126 126),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5201,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),Z6366,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2315 109),(R Z7629 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4228,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z994,Z5443,Z994,Z994⟩,⟨Z1736,(R Z6873 u64 64),Z1736,Z1736⟩,(R u49 Z2576 49)⟩,⟨⟨(R u8 Z308 8),(R (R Z4702 u62 62) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1170,Z5658,Z1170,Z1170⟩,⟨(R u45 Z1873 45),(R Z7136 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2893⟩,⟨⟨Z519,Z5074,Z519,Z519⟩,⟨Z1390,Z6034,Z1390,Z1390⟩,⟨Z2182,(R (R Z7442 u16 16) u80 80),Z2182,Z2182⟩,Z3422⟩,⟨⟨(R Z721 u80 80),(R (R Z5233 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z6470 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1019,(R Z5483 u103 103),Z1019,Z1019⟩,⟨Z1788,(R (R Z6940 u16 16) u80 80),Z1788,Z1788⟩,(R u113 Z2616 113)⟩,⟨⟨(R u8 Z360 8),Z4941,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1207 8),(R Z5717 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1962,(R (R Z7237 u64 64) u88 88),Z1962,Z1962⟩,(R u127 Z3037 127)⟩,⟨⟨Z554,Z5117,Z554,Z554⟩,⟨Z1412,(R (R Z6110 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2235,(R (R Z7466 u16 16) u80 80),Z2235,Z2235⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6682,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z7699,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4116 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,Z5335,Z930,Z930⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6785 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2511 113)⟩,⟨⟨Z218,(R (R Z4506 u62 62) u126 126),Z218,Z218⟩,⟨Z1091,Z5554,Z1091,Z1091⟩,⟨Z1828,(R Z7000 u64 64),Z1828,Z1828⟩,Z2770⟩,⟨⟨Z471,(R (R Z5000 u62 62) u126 126),Z471,Z471⟩,⟨Z1328,(R Z5790 u103 103),Z1328,Z1328⟩,⟨Z2032,(R (R Z7409 u16 16) u80 80),Z2032,Z2032⟩,(R u127 Z3246 127)⟩,⟨⟨Z593,(R Z5165 u103 103),Z593,Z593⟩,⟨(R u60 Z1433 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7506 u88 88),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4184 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R (R (R Z5395 u62 62) u103 103) u126 126),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6825 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2532 49)⟩,⟨⟨Z291,(R Z4627 u103 103),Z291,Z291⟩,⟨(R Z1144 u88 88),Z5610,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,(R Z7083 u88 88),Z1854,Z1854⟩,(R u120 Z2868 120)⟩,⟨⟨Z502,Z5057,Z502,Z502⟩,⟨Z1358,Z5935,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5211,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),(R Z6402 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2321 109),(R Z7635 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4248 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,(R Z5456 u103 103),Z999,Z999⟩,⟨Z1752,Z6892,Z1752,Z1752⟩,(R u49 Z2587 49)⟩,⟨⟨Z340,Z4908,Z340,Z340⟩,⟨Z1186,(R (R Z5678 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R Z7162 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z536,Z5091,Z536,Z536⟩,⟨Z1394,(R Z6054 u88 88),Z1394,Z1394⟩,⟨(R Z2186 u108 108),(R (R Z7447 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3454⟩,⟨⟨(R Z746 u16 16),(R Z5239 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),Z6514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z7664 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4340 u103 103),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1029,(R (R Z5501 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1800,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R u120 Z2660 120)⟩,⟨⟨(R u8 Z369 8),(R Z4958 u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1215 8),(R Z5727 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1971,Z7245,Z1971,Z1971⟩,(R u127 Z3044 127)⟩,⟨⟨Z559,Z5127,Z559,Z559⟩,⟨Z1416,Z6130,Z1416,Z1416⟩,⟨(R Z2239 u108 108),(R (R Z7477 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z6719 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z7721,Z2435,Z2435⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R (R (R Z5290 u62 62) u103 103) u126 126),Z905,Z905⟩,⟨(R u29 Z1564 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7735,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z177,Z4384,Z177,Z177⟩,⟨(R Z1037 u88 88),Z5521,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1817 u103 103),Z6962,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4972,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R (R Z7304 u16 16) u80 80),Z1976,Z1976⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z564,(R Z5140 u103 103),Z564,Z564⟩,⟨(R u60 Z1422 60),Z6154,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z7483 u16 16) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5352,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6795,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z5575 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u44 Z1833 44),(R (R Z7069 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z488,Z5015,Z488,Z488⟩,⟨Z1345,(R (R Z5809 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u8 Z2043 8),(R (R Z7415 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5181 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1445,(R (R Z6341 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z7565 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,Z5422,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z296 u72 72),Z4652,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1154,(R Z5627 u103 103),Z1154,Z1154⟩,⟨(R Z1865 u108 108),(R Z7109 u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2877 120)⟩,⟨⟨Z507,Z5062,Z507,Z507⟩,⟨Z1374,(R Z5982 u88 88),Z1374,Z1374⟩,⟨(R u44 Z2151 44),(R (R Z7434 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3359⟩,⟨⟨(R Z694 u16 16),Z5217,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z6430,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z7641 u88 88),Z2329,Z2329⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4306 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,(R Z5465 u103 103),Z1004,Z1004⟩,⟨Z1759,(R (R Z6932 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2603 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4924,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z5696 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,(R (R Z7191 u16 16) u80 80),Z1940,Z1940⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z544,Z5097,Z544,Z544⟩,⟨Z1404,Z6078,Z1404,Z1404⟩,⟨(R u44 Z2198 44),(R (R Z7455 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3462⟩,⟨⟨Z768,Z5249,Z768,Z768⟩,⟨(R u29 Z1501 29),(R Z6566 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z5313,Z921,Z921⟩,⟨(R u93 Z1581 93),Z6753,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7770,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z187,Z4402,Z187,Z187⟩,⟨Z1042,(R (R Z5530 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1821,(R Z6972 u88 88),Z1821,Z1821⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4981,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R Z5762 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,(R (R Z7398 u16 16) u80 80),Z1989,Z1989⟩,(R u60 Z3067 60)⟩,⟨⟨Z573,(R Z5149 u103 103),Z573,Z573⟩,⟨(R u60 Z1426 60),(R Z6186 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4154,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,(R (R Z5371 u62 62) u126 126),Z959,Z959⟩,⟨Z1639,(R Z6817 u64 64),Z1639,Z1639⟩,(R u113 Z2521 113)⟩,⟨⟨(R u8 Z262 8),Z4567,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1119,Z5593,Z1119,Z1119⟩,⟨Z1837,(R (R Z7073 u16 16) u80 80),Z1837,Z1837⟩,(R u120 Z2817 120)⟩,⟨⟨Z495,(R (R (R Z5034 u62 62) u103 103) u126 126),Z495,Z495⟩,⟨Z1349,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1349,Z1349⟩,⟨(R u120 Z2068 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5196,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1453,Z6350,Z1453,Z1453⟩,⟨(R u45 Z2312 45),(R (R Z7577 u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨Z991,Z5434,Z991,Z991⟩,⟨Z1712,Z6850,Z1712,Z1712⟩,(R u113 Z2558 113)⟩,⟨⟨Z300,(R (R Z4686 u62 62) u126 126),Z300,Z300⟩,⟨Z1161,(R (R Z5645 u62 62) u126 126),Z1161,Z1161⟩,⟨(R Z1869 u108 108),(R (R Z7117 u64 64) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z511,Z5068,Z511,Z511⟩,⟨Z1382,Z6006,Z1382,Z1382⟩,⟨Z2171,(R (R Z7439 u16 16) u80 80),Z2171,Z2171⟩,Z3395⟩,⟨⟨(R Z718 u80 80),Z5226,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R Z6454 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R Z7649 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4319,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z5476,Z1008,Z1008⟩,⟨Z1763,(R (R Z6936 u16 16) u80 80),Z1763,Z1763⟩,(R u113 Z2613 113)⟩,⟨⟨(R u8 Z356 8),Z4930,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1203,Z5710,Z1203,Z1203⟩,⟨Z1954,(R (R Z7200 u16 16) u80 80),Z1954,Z1954⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z548,Z5110,Z548,Z548⟩,⟨Z1409,(R Z6098 u64 64),Z1409,Z1409⟩,⟨Z2229,(R (R Z7463 u16 16) u80 80),Z2229,Z2229⟩,Z3467⟩,⟨⟨(R Z774 u80 80),Z5258,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z6614,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z7688,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5328,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R Z7852 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,(R (R Z4462 u62 62) u126 126),Z191,Z191⟩,⟨(R u93 Z1077 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z6981 u64 64) u88 88),Z1825,Z1825⟩,(R Z2757 u56 56)⟩,⟨⟨Z455,(R (R Z4989 u62 62) u126 126),Z455,Z455⟩,⟨Z1321,(R (R Z5777 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2001,(R (R Z7405 u16 16) u80 80),Z2001,Z2001⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u44 Z580 44),Z5158,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1430,(R (R Z6294 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u44 Z2257 44),Z7495,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4167,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,Z5385,Z968,Z968⟩,⟨(R Z1655 u80 80),(R Z6821 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49)⟩,⟨⟨Z282,(R (R Z4614 u62 62) u126 126),Z282,Z282⟩,⟨Z1140,(R (R Z5606 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1848,(R (R Z7079 u16 16) u80 80),Z1848,Z1848⟩,(R u127 Z2828 127)⟩,⟨⟨Z499,Z5042,Z499,Z499⟩,⟨Z1355,(R (R Z5855 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5203,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1462 u124 124),Z6378,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),(R Z7631 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z5447,Z995,Z995⟩,⟨Z1737,(R (R Z6886 u16 16) u80 80),Z1737,Z1737⟩,(R u49 Z2578 49)⟩,⟨⟨(R u8 Z309 8),(R (R Z4703 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1171,(R (R Z5661 u62 62) u126 126),Z1171,Z1171⟩,⟨(R u45 Z1886 45),Z7139,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z522,Z5081,Z522,Z522⟩,⟨Z1391,(R (R Z6042 u16 16) u80 80),Z1391,Z1391⟩,⟨(R Z2183 u108 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3433⟩,⟨⟨Z722,Z5235,Z722,Z722⟩,⟨(R u93 Z1489 93),(R Z6474 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z7661 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4334,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1023,Z1023⟩,⟨Z1789,(R (R Z6941 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z363 8),Z4947,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z5720,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1963,Z7238,Z1963,Z1963⟩,(R u127 Z3038 127)⟩,⟨⟨Z555,(R Z5119 u103 103),Z555,Z555⟩,⟨Z1413,Z6114,Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5266 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z6686 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7701,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R (R Z5338 u62 62) u126 126),Z931,Z931⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6787 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4508 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R Z5559 u103 103),Z1095,Z1095⟩,⟨(R u44 Z1829 44),(R Z7008 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u120 Z2772 120)⟩,⟨⟨Z472,Z5005,Z472,Z472⟩,⟨Z1330,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1330,Z1330⟩,⟨(R u8 Z2034 8),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z594,(R Z5167 u103 103),Z594,Z594⟩,⟨Z1440,(R (R Z6318 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7511 u64 64) u88 88),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4192,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R (R Z5401 u62 62) u126 126),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6826 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2550 113)⟩,⟨⟨Z292,(R Z4630 u103 103),Z292,Z292⟩,⟨(R Z1145 u88 88),Z5612,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1856,(R Z7095 u88 88),Z1856,Z1856⟩,(R u120 Z2869 120)⟩,⟨⟨Z503,Z5058,Z503,Z503⟩,⟨Z1359,Z5954,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5212,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z6410,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z7637 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1000,Z5457,Z1000,Z1000⟩,⟨Z1753,Z6896,Z1753,Z1753⟩,(R u49 Z2588 49)⟩,⟨⟨Z343,Z4911,Z343,Z343⟩,⟨Z1187,(R Z5680 u103 103),Z1187,Z1187⟩,⟨Z1924,(R Z7169 u64 64),Z1924,Z1924⟩,Z2946⟩,⟨⟨Z539,Z5092,Z539,Z539⟩,⟨Z1395,Z6058,Z1395,Z1395⟩,⟨Z2187,(R (R Z7450 u16 16) u80 80),Z2187,Z2187⟩,Z3455⟩,⟨⟨(R Z747 u16 16),Z5240,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),Z6534,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z7665 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4362 u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1030,Z5510,Z1030,Z1030⟩,⟨(R Z1812 u103 103),(R Z6947 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2666 120)⟩,⟨⟨(R u8 Z372 8),Z4959,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1218 8),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1972,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1972,Z1972⟩,Z3045⟩,⟨⟨Z560,Z5129,Z560,Z560⟩,⟨(R u60 Z1417 60),Z6134,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2240 u108 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3505⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨Z1553,Z6721,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z7727,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R (R Z5296 u62 62) u126 126),Z906,Z906⟩,⟨(R u29 Z1565 29),(R Z6736 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7740 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z181,Z4388,Z181,Z181⟩,⟨(R Z1038 u88 88),Z5523,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1818,Z6966,Z1818,Z1818⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4977 u62 62) u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1287 93),(R Z5753 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,(R (R Z7305 u16 16) u80 80),Z1983,Z1983⟩,(R u60 Z3061 60)⟩,⟨⟨Z565,Z5143,Z565,Z565⟩,⟨(R u60 Z1423 60),(R Z6166 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2247 44),(R (R Z7484 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z5357,Z941,Z941⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6805 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2517 113)⟩,⟨⟨Z244,Z4556,Z244,Z244⟩,⟨Z1111,(R (R Z5579 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1834,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1834,Z1834⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z489,(R (R Z5019 u62 62) u126 126),Z489,Z489⟩,⟨Z1346,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1346,Z1346⟩,⟨(R u8 Z2045 8),(R (R Z7417 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5185 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1447,(R (R Z6342 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u45 Z2303 45),(R Z7567 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z5426,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6842,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z4666 u62 62) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1155,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1155,Z1155⟩,⟨(R Z1866 u108 108),(R Z7110 u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2878 120)⟩,⟨⟨Z508,Z5064,Z508,Z508⟩,⟨Z1377,Z5990,Z1377,Z1377⟩,⟨(R u44 Z2152 44),(R (R Z7435 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3366⟩,⟨⟨(R Z695 u16 16),(R (R Z5220 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),Z6434,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R (R Z7642 u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R (R Z5471 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1760,(R (R Z6933 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2604 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4927,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1198 u88 88),(R (R Z5700 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,(R (R Z7192 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z545,(R (R Z5100 u62 62) u126 126),Z545,Z545⟩,⟨Z1406,Z6082,Z1406,Z1406⟩,⟨(R u44 Z2199 44),(R (R Z7459 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3463⟩,⟨⟨(R Z771 u80 80),(R Z5250 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z6570,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5316,Z922,Z922⟩,⟨(R u93 Z1582 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z7840,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4414 u62 62) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),Z5532,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z6974 u88 88),Z1822,Z1822⟩,Z2734⟩,⟨⟨(R u65 Z440 65),Z4982,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1304,Z1304⟩,⟨Z1994,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1994,Z1994⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u44 Z574 44),Z5150,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1427,Z6194,Z1427,Z1427⟩,⟨(R u44 Z2251 44),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,Z5375,Z960,Z960⟩,⟨Z1645,(R Z6818 u88 88),Z1645,Z1645⟩,(R u49 Z2523 49)⟩,⟨⟨(R u8 Z263 8),(R (R Z4582 u62 62) u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1127,(R (R Z5596 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u44 Z1838 44),(R (R Z7074 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z496,Z5036,Z496,Z496⟩,⟨Z1352,Z5838,Z1352,Z1352⟩,⟨(R u120 Z2070 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3318⟩,⟨⟨Z618,Z5197,Z618,Z618⟩,⟨Z1456,(R Z6354 u88 88),Z1456,Z1456⟩,⟨(R u109 Z2313 109),Z7582,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4222 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,(R Z5435 u103 103),Z992,Z992⟩,⟨Z1734,(R Z6855 u64 64),Z1734,Z1734⟩,Z2574⟩,⟨⟨(R u8 Z303 8),(R (R Z4687 u62 62) u126 126),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R Z5655 u103 103),Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z7128,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z512,(R (R Z5071 u62 62) u126 126),Z512,Z512⟩,⟨Z1383,Z6010,Z1383,Z1383⟩,⟨Z2179,(R (R Z7440 u16 16) u80 80),Z2179,Z2179⟩,Z3397⟩,⟨⟨(R Z719 u80 80),Z5228,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z6458 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R (R Z7651 u64 64) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,(R (R Z5479 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1765,(R (R Z6937 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2614 113)⟩,⟨⟨(R u8 Z357 8),(R (R Z4935 u62 62) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u8 Z1204 8),Z5712,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1957,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1957,Z1957⟩,Z2999⟩,⟨⟨Z550,(R (R Z5113 u62 62) u126 126),Z550,Z550⟩,⟨Z1410,Z6102,Z1410,Z1410⟩,⟨Z2230,(R (R Z7464 u16 16) u80 80),Z2230,Z2230⟩,Z3488⟩,⟨⟨Z776,(R Z5260 u103 103),Z776,Z776⟩,⟨(R u29 Z1508 29),Z6654,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z7694,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4114 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z5329,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6783 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2509 113)⟩,⟨⟨(R Z192 u72 72),(R (R Z4463 u62 62) u126 126),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),Z6989,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u120 Z2763 120)⟩,⟨⟨Z459,Z4991,Z459,Z459⟩,⟨Z1322,(R (R Z5781 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2002,(R (R Z7406 u16 16) u80 80),Z2002,Z2002⟩,(R u127 Z3242 127)⟩,⟨⟨(R u44 Z581 44),Z5160,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u60 Z1431 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z7500 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5390 u103 103),Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6823 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2529 49)⟩,⟨⟨Z283,(R (R Z4615 u62 62) u126 126),Z283,Z283⟩,⟨(R Z1142 u88 88),Z5608,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,(R (R Z7080 u16 16) u80 80),Z1850,Z1850⟩,(R u127 Z2831 127)⟩,⟨⟨Z500,(R (R Z5045 u62 62) u126 126),Z500,Z500⟩,⟨Z1356,Z5883,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5206 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u124 124),Z6382,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),(R Z7633 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4246 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z996,(R (R Z5452 u62 62) u126 126),Z996,Z996⟩,⟨Z1749,Z6887,Z1749,Z1749⟩,(R u49 Z2579 49)⟩,⟨⟨(R u8 Z310 8),(R (R Z4704 u62 62) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1172,(R (R Z5670 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R Z7144 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z528,Z5083,Z528,Z528⟩,⟨Z1392,Z6046,Z1392,Z1392⟩,⟨(R Z2184 u108 108),(R (R Z7444 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3451⟩,⟨⟨Z724,Z5237,Z724,Z724⟩,⟨(R u93 Z1490 93),(R Z6478 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z7662 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨Z1024,(R (R Z5492 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1791,(R (R Z6943 u16 16) u80 80),Z1791,Z1791⟩,Z2628⟩,⟨⟨(R u8 Z365 8),(R (R Z4950 u62 62) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1212,(R (R Z5723 u62 62) u126 126),Z1212,Z1212⟩,⟨Z1966,Z7239,Z1966,Z1966⟩,(R u127 Z3042 127)⟩,⟨⟨Z556,Z5122,Z556,Z556⟩,⟨Z1414,Z6118,Z1414,Z1414⟩,⟨(R Z2237 u108 108),(R (R Z7475 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5269 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z6714,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z7702,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5342,Z932,Z932⟩,⟨Z1606,(R (R Z6790 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z226 65),Z4518,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R Z5561 u103 103),Z1096,Z1096⟩,⟨Z1830,(R Z7026 u64 64),Z1830,Z1830⟩,(R u120 Z2773 120)⟩,⟨⟨Z475,(R (R Z5010 u62 62) u126 126),Z475,Z475⟩,⟨Z1335,Z5797,Z1335,Z1335⟩,⟨Z2035,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2035,Z2035⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z599,(R (R (R Z5170 u62 62) u103 103) u126 126),Z599,Z599⟩,⟨Z1441,(R (R Z6326 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u44 Z2264 44),Z7516,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4194,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R (R Z5406 u62 62) u126 126),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6828 u64 64) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2551 113)⟩,⟨⟨Z293,(R (R (R Z4642 u62 62) u103 103) u126 126),Z293,Z293⟩,⟨Z1146,(R (R Z5615 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1857,(R Z7106 u64 64),Z1857,Z1857⟩,(R u120 Z2871 120)⟩,⟨⟨Z504,Z5059,Z504,Z504⟩,⟨Z1360,Z5962,Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3351⟩,⟨⟨Z671,Z5213,Z671,Z671⟩,⟨(R u29 Z1469 29),Z6414,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z7638 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4256,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1001,Z5459,Z1001,Z1001⟩,⟨Z1754,(R Z6900 u64 64),Z1754,Z1754⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z347 u72 72),Z4916,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,(R Z5682 u103 103),Z1193,Z1193⟩,⟨Z1931,(R Z7171 u64 64),Z1931,Z1931⟩,(R u60 Z2962 60)⟩,⟨⟨Z541,Z5093,Z541,Z541⟩,⟨Z1396,Z6062,Z1396,Z1396⟩,⟨(R Z2188 u108 108),(R (R Z7451 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨(R Z748 u16 16),Z5242,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z6538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u126 126),(R (R Z7666 u64 64) u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3759⟩⟩,⟨⟨⟨Z165,(R (R Z4364 u62 62) u126 126),Z165,Z165⟩,⟨Z1031,Z5511,Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z6954,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2667 120)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4964 u62 62) u126 126),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨Z1973,(R (R Z7296 u16 16) u80 80),Z1973,Z1973⟩,(R Z3049 u124 124)⟩,⟨⟨Z561,Z5131,Z561,Z561⟩,⟨Z1418,Z6138,Z1418,Z1418⟩,⟨Z2241,(R (R Z7480 u16 16) u80 80),Z2241,Z2241⟩,Z3506⟩,⟨⟨Z894,(R (R Z5283 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1554 29),Z6722,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z7730,Z2469,Z2469⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5301 u62 62) u126 126),Z907,Z907⟩,⟨(R u29 Z1567 29),(R Z6747 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z7742,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z182,(R Z4390 u103 103),Z182,Z182⟩,⟨(R Z1040 u88 88),(R Z5524 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1819,(R Z6970 u64 64),Z1819,Z1819⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z408 1),Z4979,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5754,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1984,Z1984⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z567,(R (R Z5146 u62 62) u126 126),Z567,Z567⟩,⟨Z1424,Z6178,Z1424,Z1424⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5361 u62 62) u126 126),Z954,Z954⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6806 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2518 113)⟩,⟨⟨Z247,(R Z4559 u103 103),Z247,Z247⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨(R u44 Z1835 44),(R (R Z7071 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2810 u56 56)⟩,⟨⟨Z491,(R (R Z5027 u62 62) u126 126),Z491,Z491⟩,⟨Z1347,(R Z5823 u103 103),Z1347,Z1347⟩,⟨(R u8 Z2048 8),(R (R Z7418 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R Z615 u108 108),Z5194,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1450,(R (R Z6343 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u45 Z2304 45),(R Z7570 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,(R (R Z5429 u62 62) u126 126),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113)⟩,⟨⟨Z298,(R (R Z4667 u62 62) u126 126),Z298,Z298⟩,⟨Z1158,Z5633,Z1158,Z1158⟩,⟨Z1867,(R Z7112 u88 88),Z1867,Z1867⟩,(R u120 Z2880 120)⟩,⟨⟨Z509,(R Z5065 u103 103),Z509,Z509⟩,⟨Z1380,Z5994,Z1380,Z1380⟩,⟨Z2156,(R (R Z7436 u16 16) u80 80),Z2156,Z2156⟩,Z3392⟩,⟨⟨Z696,Z5223,Z696,Z696⟩,⟨(R u29 Z1477 29),(R Z6449 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z7644 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4316,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,(R Z5473 u103 103),Z1006,Z1006⟩,⟨Z1761,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1761,Z1761⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z352 u103 103),Z4928,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1199 u88 88),Z5708,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1946,(R (R Z7193 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z546,Z5106,Z546,Z546⟩,⟨Z1407,Z6086,Z1407,Z1407⟩,⟨Z2204,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2204,Z2204⟩,Z3464⟩,⟨⟨(R Z772 u80 80),Z5251,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z6582,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2393 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5322,Z923,Z923⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6780 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2506 113),(R Z7841 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4416 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1070 93),(R Z5534 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1823 44),(R Z6976 u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u65 Z441 65),(R Z4983 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5768,Z1307,Z1307⟩,⟨Z1996,(R (R Z7400 u16 16) u80 80),Z1996,Z1996⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u44 Z575 44),(R (R Z5155 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u60 Z1428 60),Z6198,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7489 u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4159 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z5376,Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6819 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2525 49)⟩,⟨⟨Z267,(R (R Z4583 u62 62) u126 126),Z267,Z267⟩,⟨Z1128,(R Z5600 u103 103),Z1128,Z1128⟩,⟨Z1845,(R (R Z7076 u16 16) u80 80),Z1845,Z1845⟩,(R u120 Z2820 120)⟩,⟨⟨Z497,Z5037,Z497,Z497⟩,⟨Z1353,(R (R Z5841 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u120 Z2073 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5198,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1460,Z6362,Z1460,Z1460⟩,⟨(R u109 Z2314 109),(R Z7622 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4224 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z5441 u62 62) u126 126),Z993,Z993⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,Z2575⟩,⟨⟨(R u8 Z306 8),(R (R Z4688 u62 62) u126 126),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1169,Z5656,Z1169,Z1169⟩,⟨Z1871,Z7131,Z1871,Z1871⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z518,Z5073,Z518,Z518⟩,⟨Z1388,Z6030,Z1388,Z1388⟩,⟨Z2180,(R (R Z7441 u16 16) u80 80),Z2180,Z2180⟩,Z3401⟩,⟨⟨(R Z720 u80 80),Z5230,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6462 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z7652 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4329,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R Z5481 u103 103),Z1018,Z1018⟩,⟨Z1770,(R (R Z6938 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2615 113)⟩,⟨⟨(R u8 Z359 8),Z4940,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1206,(R (R Z5715 u62 62) u126 126),Z1206,Z1206⟩,⟨Z1961,Z7206,Z1961,Z1961⟩,(R u60 Z3009 60)⟩,⟨⟨Z551,Z5116,Z551,Z551⟩,⟨Z1411,Z6106,Z1411,Z1411⟩,⟨Z2232,(R (R Z7465 u16 16) u80 80),Z2232,Z2232⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5261,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6674,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7695,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4115 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R Z5332 u103 103),Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2510 113)⟩,⟨⟨(R Z193 u72 72),(R (R Z4464 u62 62) u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1083 93),(R Z5551 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),Z6996,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u120 Z2764 120)⟩,⟨⟨Z465,Z4997,Z465,Z465⟩,⟨Z1327,(R Z5789 u103 103),Z1327,Z1327⟩,⟨Z2030,(R (R Z7408 u16 16) u80 80),Z2030,Z2030⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z586 u16 16),(R (R Z5163 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z6310 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7501 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4183 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5392 u103 103),Z970,Z970⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6824 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2530 49)⟩,⟨⟨Z290,(R (R Z4616 u62 62) u126 126),Z290,Z290⟩,⟨(R Z1143 u88 88),(R Z5609 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1851,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1851,Z1851⟩,(R u120 Z2867 120)⟩,⟨⟨Z501,(R (R Z5049 u62 62) u126 126),Z501,Z501⟩,⟨Z1357,(R Z5907 u88 88),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5208,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),Z6390,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),(R Z7634 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4247 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z5455,Z998,Z998⟩,⟨Z1751,(R Z6889 u88 88),Z1751,Z1751⟩,(R u49 Z2586 49)⟩,⟨⟨Z320,Z4906,Z320,Z320⟩,⟨Z1173,(R Z5672 u103 103),Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z7149,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z531,(R (R Z5086 u62 62) u126 126),Z531,Z531⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨(R Z2185 u108 108),(R (R Z7445 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3452⟩,⟨⟨(R Z745 u16 16),Z5238,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6490 u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z7663 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3741⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4338 u103 103),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1025,(R (R Z5497 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1799,(R (R Z6944 u16 16) u80 80),Z1799,Z1799⟩,(R Z2651 u56 56)⟩,⟨⟨(R u8 Z366 8),Z4953,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1213 8),(R Z5725 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1969,Z7242,Z1969,Z1969⟩,(R u127 Z3043 127)⟩,⟨⟨Z557,(R (R Z5125 u62 62) u126 126),Z557,Z557⟩,⟨Z1415,(R Z6122 u88 88),Z1415,Z1415⟩,⟨(R Z2238 u108 108),(R (R Z7476 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5275 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7720,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4130,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z5347,Z933,Z933⟩,⟨(R Z1627 u16 16),(R (R Z6791 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4546 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1106,Z1106⟩,⟨Z1831,(R Z7030 u64 64),Z1831,Z1831⟩,(R u120 Z2776 120)⟩,⟨⟨Z478,(R Z5013 u103 103),Z478,Z478⟩,⟨Z1336,(R (R Z5800 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u8 Z2037 8),(R (R Z7412 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z605,Z5173,Z605,Z605⟩,⟨Z1442,(R (R Z6330 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z7519,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z984,(R (R Z5410 u62 62) u126 126),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1147 u88 88),Z5620,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,(R Z7107 u88 88),Z1860,Z1860⟩,(R u120 Z2872 120)⟩,⟨⟨Z505,Z5060,Z505,Z505⟩,⟨Z1362,(R (R Z5970 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2136,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2136,Z2136⟩,Z3352⟩,⟨⟨(R Z692 u16 16),(R Z5214 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),Z6418,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z7639 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4260,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1002,(R (R Z5462 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1755,(R Z6916 u64 64),Z1755,Z1755⟩,(R u49 Z2591 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4919 u62 62) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u88 88),(R (R (R Z5685 u62 62) u103 103) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,(R (R Z7173 u16 16) u80 80),Z1936,Z1936⟩,Z2982⟩,⟨⟨Z542,(R Z5094 u103 103),Z542,Z542⟩,⟨Z1401,Z6066,Z1401,Z1401⟩,⟨Z2189,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3458⟩,⟨⟨Z750,(R (R Z5245 u62 62) u126 126),Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),Z6546,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2382,(R Z7675 u88 88),Z2382,Z2382⟩,Z3762⟩⟩,⟨⟨⟨Z175,Z4370,Z175,Z175⟩,⟨Z1035,Z5516,Z1035,Z1035⟩,⟨(R Z1814 u103 103),(R Z6958 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2670⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4969,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1255 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z7298 u16 16) u80 80),Z1974,Z1974⟩,(R u60 Z3054 60)⟩,⟨⟨Z562,(R (R Z5136 u62 62) u126 126),Z562,Z562⟩,⟨Z1419,Z6146,Z1419,Z1419⟩,⟨(R u44 Z2243 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3528⟩,⟨⟨Z900,(R Z5285 u103 103),Z900,Z900⟩,⟨(R u29 Z1555 29),Z6725,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,(R Z7731 u64 64),Z2475,Z2475⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24442 ok24442)
