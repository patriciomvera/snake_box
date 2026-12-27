import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s29584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 8560036924712169029644) (lf 57349)) (node (lf 1026915284114751620) (lf 7084261376612771282968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1130531059885998102) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572078723204) (lf 139646432993296) (lf 90169885884436) (lf 83572078723204)) (node (lf 103915728511117) (lf 9372026936926361485336) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 12214403126) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 138000521166896) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 963875879145463872) (lf 16509747256) (lf 12013723795)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 123158993305676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310192311) (lf 5460866824533992112136) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 94562832187408) (lf 8781713119864653971494) (lf 48929945346069)) (node (lf 1564843) (lf 95669054717996) (lf 1564843) (lf 1564843)) (node (lf 1008927826794610844) (lf 1130481581190922252) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359007) (lf 8707655911099364409352) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3473755) (lf 6493929531958414721038) (lf 1597587)) (node (lf 3288653861) (lf 95667712540696) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 7896161322331974303790) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 13959913552) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 918820090991370268) (lf 90170020102166) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 9371720694350722990108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 8265105215404137693238) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 16845045816) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 1080976073842098252) (lf 15838576728) (lf 99516339626131)) (node (lf 103915996881045) (lf 8855220868584682405918) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 139652339056726) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884494345342271550) (lf 7231763262812585050120) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268885140) (lf 12080021520) (lf 1062946276331159600) (lf 10268885140)) (node (lf 4094074909) (lf 9371765739143089799212) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 85221547114508) (lf 6510288977) (lf 6510288977)) (node (lf 3440941) (lf 7674737322161552801800) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 134149948997646) (lf 10000375941)) (node (lf 3825606665) (lf 7822239225953552613400) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453641) (lf 7822284277342989189172) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 90170355810340) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 1144001175226966046) (lf 108862657576996) (lf 1171471)) (node (lf 3288719405) (lf 7896026204447548293148) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 123158187999296) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 1062957274601717828) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7822230218758660702340) (lf 711652306021711888) (lf 1062939679261130788) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 7527136360068471586846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765570287955020955674) (lf 1130481580922486792) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 675614716802023432) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 589840) (lf 8707755023276515573828) (lf 121508719730837)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1130500273023090702) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 9076842994153359736840) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 1071934784022183950) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1143997876692123672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 8265096207105371308084) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 137999850078246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 864790088998453300) (lf 107763951239216) (lf 44531361898505)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 1080976068271767624) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 114359611883600) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 10469212176) (lf 9003074047650059616292) (lf 118209782161559)) (node (lf 3825655833) (lf 116558836432926) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 882790748243132424) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 738665109437841416) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140077751713934) (lf 1144030862041055248) (lf 1062977062656868440) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 85222083723284) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 96766418878476) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 1044912086343680012) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 9371657641756916432920) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943860034904130) (lf 1008901980485648430) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 11006148635) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 819738699561877528) (lf 9932832788) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 711654507863588892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 112162400469046) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946225) (lf 1130533260654116912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944596496403) (lf 1144019866924638272) (lf 129755526299716) (lf 15944596496403)) (node (lf 31339638579237) (lf 774706002158518302) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 8855392030659290234956) (lf 135804116164759) (lf 135804116164759)) (node (lf 16510779624) (lf 6493884492663606050824) (lf 16510779624) (lf 16510779624))) (node (node (lf 31337759285257) (lf 1080958476085461008) (lf 96762929283120) (lf 31337759285257)) (node (lf 1466523) (lf 9371729710346070769708) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 738675560435449868) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 74772696727560) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8559964868217642598414) (lf 1409359877)) (node (lf 3825606695) (lf 9371729699350954491928) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 2056280) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049483) (lf 1008895937198424092) (lf 10067050518) (lf 95118293049483)) (node (lf 105015240155303) (lf 8264925057125391384604) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 9371954895824997842998) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 130852286480440) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339658901) (lf 16107044931) (lf 129757942218856) (lf 99516339658901)) (node (lf 1098981675319574676) (lf 7896017198347805163550) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287332377) (lf 8265105231896812109908) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555359906676926) (lf 8559928836122088685576) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 237595) (lf 864791188308672528) (lf 1098986069003108408) (lf 237595)) (node (lf 499741) (lf 7896071249239915102252) (lf 499741) (lf 499741)) (node (lf 15101313244) (lf 1062934733606715404) (lf 15101313244) (lf 15101313244)) (node (lf 3408175) (lf 8781541966586139164680) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7305649321597894688782) (lf 13221666949)) (node (lf 10920724719606016802824) (lf 9371765728147973521432) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 48933703852101) (lf 954862082686779444) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823949) (lf 1044925283906158628) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 129753378816036) (lf 96217938911371)) (node (lf 3288719377) (lf 105563585773596) (lf 3288719377) (lf 3288719377)) (node (lf 8929188018558074372242) (lf 8265096213702441074752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 819738698689216528) (lf 8560172045895129923620) (lf 30238650343447)) (node (lf 135801968320663) (lf 8855301933377975222302) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130485978969063432) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 91268592222216) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873420) (lf 139646433034256) (lf 1062957271447437380) (lf 990895282651873420)) (node (lf 4228243487) (lf 9371864818334892130348) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130511268139532302) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 6051171644292049518604) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 59926672416805) (lf 9371864807339775852568) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 8855401024664405458996) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 1130533259983028262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398541) (lf 1080962874132160564) (lf 127555160834096) (lf 44533509398541)) (node (lf 105564995961004) (lf 9371864809538799108124) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 16107044936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 1071971070926241872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 1144000075715018768) (lf 1044926379994841126) (lf 100615985488007)) (node (lf 4362543129) (lf 139648580960286) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 936833943771676680) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 6494001586253917896712) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 6346382606463792283672) (lf 1351843) (lf 1351843)) (node (lf 106115624304816) (lf 98967723868206) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241477) (lf 85222083985428) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 9395961868) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 882782498684698636) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 94568200896536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 7896125293534955274286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 16845684774) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 954846689523949592) (lf 882786895388934164) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 8855148809891132719132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 1130538758212337712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 1597512) (lf 127556637229126) (lf 46731190542357)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 8855446073854818779212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1999080) (lf 630578720528236552) (lf 1999080) (lf 1999080))) (node (node (lf 10330428896601853558792) (lf 11677319184) (lf 8560172052492199690288) (lf 10330428896601853558792)) (node (lf 2056347) (lf 7896017206044386557996) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130500272888872972) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 9529917454) (lf 2483134469)) (node (lf 7046897703) (lf 98966247473176) (lf 7046897703) (lf 7046897703)) (node (lf 126457193447558) (lf 9371954891426951331886) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943787) (lf 16846258284) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 819741998096760862) (lf 747680005273993238) (lf 112710479093893)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078722576) (lf 1080969471201968192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 891820488761327684) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136316053) (lf 1008922871206674499) (lf 135255903092846) (lf 117110136316053)) (node (lf 31339772698647) (lf 7084369466302363254814) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 9372026969911710318676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040449) (lf 5534689829625983565832) (lf 1040449) (lf 1040449))) (node (node (lf 1269907) (lf 1008906378532012048) (lf 127550328864824) (lf 1269907)) (node (lf 12685058221) (lf 918828887084433452) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1130537656284774412) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 8560226073697495678984) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 8560036925811680657422) (lf 4764803079)) (node (lf 7181033515) (lf 8265006119719660945432) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 1144013269854912564) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218402152652) (lf 1130500274633703462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95667109314694) (lf 1008900885470511148) (lf 108862791794726) (lf 95667109314694)) (node (lf 4362477613) (lf 8855301932278463594524) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 8855401031261475225664) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 108862053744710) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 963853888912556048) (lf 8560181053094384680996) (lf 87421443301523)) (node (lf 1107986125593821334) (lf 963857187447832606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 108860778528776) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 1144026463994478608) (lf 936857580050448454) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 137998239465486) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 7674485122781442850828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677860873) (lf 94562496643088) (lf 936826793724870670) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 139648178307096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 9372026952319524274228) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1130538757541249062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429028706310520840) (lf 963870381587324982) (lf 13153894456) (lf 82209907429028706310520840)) (node (lf 131954281685164) (lf 139648446742556) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 1144030862041055304) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1062977065811017832) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 819741997224149008) (lf 8707755006783841157158) (lf 6715326495144419672198)) (node (lf 417835) (lf 9371900839435329765406) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 8707610875103090622472) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 7526974227183351070744) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 7896026214343152943150) (lf 12953567408) (lf 12953567408)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 135249326424076) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 1062926485121859596) (lf 1335431)) (node (lf 1035927981531652258) (lf 9371720692151699734552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276964839618) (lf 117659421818926) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 2056248) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 711654507528044572) (lf 1062930883168108564) (lf 15944059559941)) (node (lf 61026184060943) (lf 7527046286976412385308) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 139650191573046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194641) (lf 138001997414456) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 13690830915) (lf 127557308317776) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 131955623329876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958573) (lf 6051171642093026263048) (lf 958573) (lf 958573))) (node (node (lf 10330573028832560971784) (lf 819754091852234768) (lf 8560181059691454447664) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 1130511268005314572) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 8707745983091911983112) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9530179598) (lf 9463472261)) (node (lf 7046832165) (lf 7084369463003828371480) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194637) (lf 747687700647411739) (lf 7584194637) (lf 7584194637))) (node (node (lf 918820095354028164) (lf 10603749406) (lf 936831191771381782) (lf 918820095354028164)) (node (lf 8781505959783715651726) (lf 9371756723147742019612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430988) (lf 8855355995265201438784) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 107762542116932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283269) (lf 1144037459110920259) (lf 8707610890496253411364) (lf 117110136283269)) (node (lf 65424633159703) (lf 8264961087021922041886) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 9372026976508780085344) (lf 761939) (lf 761939)) (node (lf 925761) (lf 9002677715489687502856) (lf 925761) (lf 925761))) (node (node (lf 10478164998020038606868) (lf 1008911876090232848) (lf 1071986461069115448) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1008900880974020652) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 16845488142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 1098953083654438920) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 792711605648752654) (lf 9597689991)) (node (lf 15772000427) (lf 954846689523990552) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 123157382692916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 1130511269750145062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 1144008871808360492) (lf 129753513033766) (lf 9346855575561)) (node (lf 62125695672337) (lf 954848888547246108) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726246480931749908) (lf 9372026958916594040896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 1130533262130511942) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985504407) (lf 711654505045000208) (lf 1098968476817227812) (lf 100615985504407)) (node (lf 3825655861) (lf 7896125284738862252062) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 792718755695558664) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 129751499767816) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 16107044880) (lf 9003083073541012045894) (lf 855771350710796430)) (node (lf 12819292319) (lf 8855392013067104190508) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1071941932995690510) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 666609716570521612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 548880) (lf 82473304375316) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 8855401009271242670104) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 7896071254737473241142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796782) (lf 1130511270421233712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 107215269199936) (lf 15570108472) (lf 1204243)) (node (lf 7717953587) (lf 9371900838335818137628) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 1144037459110920264) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 1130538761970434152) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 1144001175226662928) (lf 1062940778773020710) (lf 7896026205551489900678)) (node (lf 1548459) (lf 8855446048566051340318) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1130537656016338952) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 7305703361494888349704) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 8855139800492854706200) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 85222217941014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 8781388846397831544844) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 7674638245168773726220) (lf 286725)) (node (lf 1026919682161262724) (lf 711652308840333336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 9371810776238875213870) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130533258909286422) (lf 7986864231) (lf 7986864231))) (node (node (lf 10201669766) (lf 702645109250031640) (lf 96766955749396) (lf 10201669766)) (node (lf 130304007577741) (lf 6346391615862070296604) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 963870381587365942) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 1044931880975925296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 108864805060676) (lf 14161207443)) (node (lf 16308953267) (lf 9371954881531346681884) (lf 16308953267) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 131955086458956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372058511608756486326) (lf 76974940848136) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759301641) (lf 11543085072) (lf 9003074048749571244070) (lf 31337759301641)) (node (lf 1564827) (lf 7895990184446622285868) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 698139315498287116) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 9002803816279254106120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 675618013189423118) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 7822203197156533583896) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504451858498) (lf 8265096203806836424750) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040712) (lf 16846028880) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 10469531676) (lf 10066788374) (lf 42334217805837)) (node (lf 91277957880799342247591950) (lf 7084333436405832597532) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 8855401025763917086774) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 127553751547960) (lf 7583965233) (lf 7583965233))) (node (node (lf 117108525670547) (lf 14227767363) (lf 15972810840) (lf 117108525670547)) (node (lf 134702322458773) (lf 9371729702649489375262) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 131956428636256) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443678942) (lf 7305550239107557474312) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84122707067016) (lf 954862082686615568) (lf 1098975073886994480) (lf 84122707067016)) (node (lf 499765) (lf 7527136367765052981292) (lf 499765) (lf 499765)) (node (lf 12986944728738600517712) (lf 137998105247756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 891787498916200456) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 135249460641806) (lf 11074117765)) (node (lf 7046897713) (lf 7896026202248525037592) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057873101) (lf 882795697320525860) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25839664226315) (lf 783720904101576748) (lf 114360215797796) (lf 25839664226315)) (node (lf 35737416622125) (lf 8264961085922410414108) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 131954281152576) (lf 14295916691) (lf 14295916691)) (node (lf 1085497268139327664) (lf 1130533261996294212) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230220957683957892) (lf 774702701744422928) (lf 1098968476816965668) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 698139315229851656) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 8707538817509052563464) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 116553870278672) (lf 936856480538820676) (lf 846763051944411276)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 85221681070094) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 9003074032256896827400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 7305793436785970806798) (lf 11208351879)) (node (lf 1417261) (lf 112160387203096) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8855392017465150701620) (lf 13758980235) (lf 13758980235)) (node (lf 110621361578709332567834670) (lf 1044926383417786406) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44533509398543) (lf 98960878886964) (lf 108863462883376) (lf 44533509398543)) (node (lf 132503030849709) (lf 7896125283639350624284) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470204565) (lf 1144026463994478664) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 138002668650576) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 954848888546885648) (lf 792724797640802342) (lf 100615985488019)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1130511267736879112) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 8560027915313891016712) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 1080987063388209168) (lf 1071986461069115480) (lf 303139)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 137998641856532) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 9395699724) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1062926485121597452) (lf 1106053)) (node (lf 3154436103) (lf 6641602569237720039448) (lf 3154436103) (lf 3154436103)) (node (lf 97926090784102505085681668) (lf 1080959575597318190) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 11007123492) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 864774695835664408) (lf 129752305074196) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 7526983236581629083676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7896125297933001785398) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 1071953478740197424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 112155286896707) (lf 135253084520516) (lf 29139004465171)) (node (lf 31339638579221) (lf 7527046288075924013086) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 8265105227498765598796) (lf 135804653068487) (lf 135804653068487)) (node (lf 2015476) (lf 7231754255613330292744) (lf 2015476) (lf 2015476))) (node (node (lf 48929945329673) (lf 1144008871808172048) (lf 1044931877552980016) (lf 48929945329673)) (node (lf 2056371) (lf 810742495758942252) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 747682759690207244) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 1044909887320424456) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 90169483231246) (lf 2483101701)) (node (lf 3288653833) (lf 7084360455804573614104) (lf 3288653833) (lf 3288653833)) (node (lf 12027736550504384708614) (lf 8855401021365870575662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 15570526312) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 1008913529384468508) (lf 129752439291926) (lf 112710479093899)) (node (lf 97318524477583) (lf 8855220867485170778140) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843385361) (lf 9372026953419035902006) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 138004682096696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525703317) (lf 17046683715) (lf 135255500439656) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 8264952079822667284510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972287513) (lf 8855401042256591503444) (lf 48933972287513) (lf 48933972287513)) (node (lf 9408965512754617893054) (lf 8707502788712033533960) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253979) (lf 100060390408208) (lf 1062958370958917688) (lf 253979)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1130533258238197772) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 9002902895471056437256) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 738668410120208398) (lf 13221798021)) (node (lf 10920940896786848202788) (lf 105563317338136) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874309) (lf 963869282075738164) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 1062939682415673380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 135250937036836) (lf 96217938911367)) (node (lf 7583703087) (lf 7822284264148849655836) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 83567715745808) (lf 8707745998485074772004) (lf 47830836387863)) (node (lf 855784546461073558) (lf 9371810767442782191646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 10402988040) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 96766150443016) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 13690830864) (lf 1098986069003272260) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 116559775957036) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1130512367651176462) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 6493893502061884063756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 7674737325460087685134) (lf 13356032135)) (node (lf 59926672416781) (lf 117657945423896) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 9371909858729212428340) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735783) (lf 1071947981182058534) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398537) (lf 1144013269854871604) (lf 129754184122416) (lf 44533509398537)) (node (lf 131953275027628) (lf 117658213859356) (lf 131953275027628) (lf 131953275027628)) (node (lf 1098995421161226388) (lf 17046683720) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 127553751547992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 774706000279355408) (lf 1062940778772758566) (lf 118208171532423)) (node (lf 499755) (lf 7896161313535881281566) (lf 499755) (lf 499755)) (node (lf 761941) (lf 85221278679048) (lf 761941) (lf 761941)) (node (lf 3490065) (lf 747672308692598792) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 6420169582758764707864) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 8264952088618760306734) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 127552744914956) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 8560172032700990390284) (lf 1597573)) (node (lf 100617059360903) (lf 7822194189957278826520) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 8855355985369596788782) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 11812429872) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 963853888912908312) (lf 891794094777892884) (lf 1155085)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 117659958689846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194665) (lf 107762541953080) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801155093) (lf 139646433034307) (lf 129755660517446) (lf 46732801155093)) (node (lf 64325255864357) (lf 8855211861385427648542) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 9371954907919625748556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 8559919828922833928200) (lf 2089211) (lf 2089211))) (node (node (lf 10330573011789929414664) (lf 1008901980485435408) (lf 8707746005082144538672) (lf 10330573011789929414664)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 85221546852364) (lf 17114603743) (lf 17114603743)) (node (lf 3375401) (lf 7674728314962298044424) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 107761669537806) (lf 4630618117)) (node (lf 7046750217) (lf 8264952076524132401176) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575395639430) (lf 9372026949020989390894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 16846274670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 864777994370547742) (lf 82469278122006) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 7896017197248293535772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 1144019866924679232) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 1130512371275055172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626117) (lf 1144030862041055299) (lf 135256305746036) (lf 99516339626117)) (node (lf 65424767508519) (lf 819741998432305182) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691792317210438467608) (lf 8855446079352376918102) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523751521) (lf 81372987424776) (lf 8523751521) (lf 8523751521))) (node (node (lf 1269899) (lf 1144014369366392848) (lf 129749620555832) (lf 1269899)) (node (lf 12685058205) (lf 11543314476) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1107970729880502284) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 8707800026287440527368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 792711603501269006) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 8855301930079440338968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 112162266251316) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152620) (lf 91269867438118) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95668115988618) (lf 1008900880973979692) (lf 114360350015526) (lf 95668115988618)) (node (lf 3288702993) (lf 9371810766343270563868) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 9371909865326282195008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 138001997561926) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834835) (lf 1008889885857349648) (lf 8707755005684329529380) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 1080950779504295966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 747672307484549128) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 114358336749576) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 14227767312) (lf 8560226107782356140102) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 139649520484396) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1044920335231418382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 639588118806249484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 107213926793232) (lf 8560226076996030562318) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 8265096191712208519192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 7527136373262611120182) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 96767425577008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10035389090457605750796) (lf 1008906378532012067) (lf 13288128568) (lf 10035389090457605750796)) (node (lf 1466419) (lf 7896161312436369653788) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1080981565829988424) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 1130533264412213352) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 864777994168942608) (lf 9002902911963730853926) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 8265105202209998159902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761885) (lf 1130533257969762312) (lf 761885) (lf 761885)) (node (lf 3424537) (lf 9002758780282980319240) (lf 3424537) (lf 3424537))) (node (node (lf 3557138469) (lf 85772107743256) (lf 3557138469) (lf 3557138469)) (node (lf 12953551024) (lf 8264961095818015064110) (lf 12953551024) (lf 12953551024)) (node (lf 16443547845) (lf 1130494776001740822) (lf 16443547845) (lf 16443547845)) (node (lf 3375433) (lf 6125057699778824273932) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 81373390077966) (lf 1597575)) (node (lf 1035923583015338118) (lf 6641611576436974796824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954875284410613892) (lf 123156980039726) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 13154607172) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582149) (lf 774704902311346204) (lf 936830092259754004) (lf 24740152582149)) (node (lf 61026049810471) (lf 94568469331996) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 8265096208204882935862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194609) (lf 114359611818040) (lf 7584194609) (lf 7584194609))) (node (node (lf 86321931657363) (lf 954875276826345539) (lf 129756331606096) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 95668115193886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 139652204838996) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711431637323710524) (lf 6124958618387998687240) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84122774184073) (lf 864790088797028368) (lf 8707755012281399296048) (lf 84122774184073)) (node (lf 4362575901) (lf 100067101294636) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 891797947766325260) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 8781532959386884407304) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 127552879132686) (lf 10000343173)) (node (lf 3825508361) (lf 819738699897421848) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 8855256909476329340980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194605) (lf 747687708499165220) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891447050372) (lf 954849988058832926) (lf 91270471270436) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 7084369465202851627036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107962577) (lf 9371864829330008408128) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367919587504) (lf 138001863344196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6641530511650192507012) (lf 1144037463741677664) (lf 9002758795676143108132) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 8855256897381701435422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 698134917183275016) (lf 778323) (lf 778323)) (node (lf 794689) (lf 82472499068936) (lf 794689) (lf 794689))) (node (node (lf 10478164998020038606860) (lf 1080969471201902608) (lf 1099008059235991608) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 1080958476085690412) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 8707908112678497615880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 8560081961807954444302) (lf 10134560903)) (node (lf 11745452171) (lf 963853888912949272) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 131953475846196) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994217999302828) (lf 1130512369261789222) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 26939175854093) (lf 1144021519279570988) (lf 130853024677926) (lf 26939175854093)) (node (lf 4362477585) (lf 1008892084880998428) (lf 4362477585) (lf 4362477585)) (node (lf 134704470319301) (lf 13690830920) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 1130534361642156102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171548823) (lf 810733698323546128) (lf 8707908128071660404772) (lf 118208171548823)) (node (lf 31339772813337) (lf 8265060166213724373022) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1130500272620437512) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 130851011411976) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 17046683664) (lf 1044949469739286608) (lf 999886538786652302)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1130534357884059662) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 82472767504396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 83572078723204) (lf 1597456) (lf 675621311724306452) (lf 83572078723204)) (node (lf 97318390292645) (lf 9371909843336049639448) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 8265006136212335362102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144046262788374702) (lf 891809493645049904) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 918839882200670272) (lf 15838576696) (lf 1543675923)) (node (lf 12282405043) (lf 8265105201110486532124) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1144046255204073544) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1130537662727225452) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 783720896249823248) (lf 1098969576328855590) (lf 7896026205551422750854)) (node (lf 1548443) (lf 9371954882630858309662) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1107970729612066824) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 7674638242969750470664) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436549) (lf 9371648634557661675544) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 137998776074262) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 9002749775282748817420) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 792710506137124876) (lf 90119)) (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 11677532206) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130534358420930582) (lf 7449927751) (lf 7449927751))) (node (node (lf 10201669764) (lf 711652308504789016) (lf 9932570644) (lf 10201669764)) (node (lf 130303739076749) (lf 6420178592157042720796) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1080963973643829302) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211053) (lf 1130531061630828592) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 13154058308) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 6420241643651337650206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 139651667968076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896681) (lf 6051162634893771505672) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945346057) (lf 954857684640038928) (lf 882802288551723056) (lf 48929945346057)) (node (lf 2056383) (lf 8264925065921484406828) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 882780298319167496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7305586271203111387150) (lf 1089541)) (node (lf 2617548809) (lf 7895990173451506008088) (lf 2617548809) (lf 2617548809)) (node (lf 12027664485213765386246) (lf 8855392014166615818286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145191) (lf 720923) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 954848888547205148) (lf 108861718052886) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 95667980976156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 9371909859828724056118) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 138004279394360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283283) (lf 14362001475) (lf 16375513176) (lf 117110136283283)) (node (lf 846776247694688404) (lf 810734799177547806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106505241) (lf 139653010145376) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555360443678910) (lf 7674485120582419595272) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10268885128) (lf 1080962874132037648) (lf 891820483057057848) (lf 10268885128)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1044920335097200652) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506477) (lf 8560181037701221892104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 7046832137) (lf 8264961083723387158552) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 8855301945472603127860) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 891802896575283236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 878297596391964716) (lf 11006574628) (lf 25840603766799)) (node (lf 26941189365777) (lf 9371765730346996776988) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 139650862661696) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 783709901133381648) (lf 7305793448880598712356) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 7822284265248361283614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 1130484879457419272) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 9002686722688942260232) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 123151745351696) (lf 8560226106682844512324) (lf 990878240020267148)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 137998239203342) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 9003083039456151584776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 7674728318260832927758) (lf 13355835527)) (node (lf 26941055131661) (lf 7822338305145354944536) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 9371900851529957670964) (lf 15772246155) (lf 15772246155)) (node (lf 13503521126143666995246) (lf 1130531060959739942) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175837705) (lf 12080144436) (lf 114361021104176) (lf 26939175837705)) (node (lf 132504104607919) (lf 8265060165114212745244) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 14362001480) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 1044949473161969744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 1008892084880637968) (lf 8560081975002093977638) (lf 118208171532435)) (node (lf 35737953542169) (lf 123155906297886) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 891797947497889800) (lf 794717) (lf 794717)) (node (lf 3375377) (lf 8707601867903835865096) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 1144037459110920208) (lf 1099008059235991640) (lf 319523)) (node (lf 4362543153) (lf 9371954890327439704108) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 891797948303196180) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 108861046964236) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1098955282677432332) (lf 1138821)) (node (lf 6912598055) (lf 7084324427007554584600) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 1144009971320029230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 11140382747) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 83567716098072) (lf 130851816718356) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 86871887822876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211025) (lf 1130534360165761072) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190509587) (lf 112163272884296) (lf 114362497499206) (lf 46731190509587)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 8855401037858544992332) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510779624) (lf 7305541231908302716936) (lf 16510779624) (lf 16510779624))) (node (node (lf 48932092846101) (lf 864786790262095888) (lf 7305793455477668479024) (lf 48932092846101)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 1062924286098341896) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 91268994875406) (lf 4630585349)) (node (lf 7046832167) (lf 810731500642664472) (lf 7046832167) (lf 7046832167)) (node (lf 126458200121538) (lf 9371909855430677545006) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 16846225512) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 1080949679992627228) (lf 130851950936086) (lf 112711552835723)) (node (lf 131403519221927) (lf 9371729701549977747484) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 12885491776) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 138005084799032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516071190661) (lf 17047249022) (lf 130857722298476) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 8855247890182446678046) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287234073) (lf 9371909876321398472788) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040497) (lf 8781289765007005958152) (lf 1040497) (lf 1040497))) (node (node (lf 1286299) (lf 918834384642424848) (lf 1098987168514752568) (lf 1286299)) (node (lf 12953559213) (lf 8855301941074556616748) (lf 12953559213) (lf 12953559213)) (node (lf 15101313232) (lf 1071941932861472780) (lf 15101313232) (lf 15101313232)) (node (lf 3506479) (lf 9076689871766028861448) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3285391) (lf 6494001589552452780046) (lf 1105927)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1008905279020531764) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057627309) (lf 1071946881670430756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 96768163708966) (lf 783713206178758790)) (node (lf 35737416622097) (lf 7896071240443822080028) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 9371900858127027437632) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 936857584546742342) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 10200743952) (lf 9002893903664964468772) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 10603790366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827027) (lf 16845438984) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 9127264264) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1008918473160097808) (lf 9003074065242245660740) (lf 1302559)) (node (lf 8523341855) (lf 117659287601196) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 936833944174329870) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 7231763265011608305676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 891790797451083790) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 8855446060660679245876) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 1130534359494672422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10035244958226898321416) (lf 100060390514742) (lf 134152230699056) (lf 10035244958226898321416)) (node (lf 1080969475564880044) (lf 123155772080156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 963886874261880904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 138004279394392) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782210711) (lf 783713199668314128) (lf 8707745999584586399782) (lf 118209782210711)) (node (lf 516147) (lf 8265096195010743402526) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 137997836812296) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 1400995) (lf 6715317487938654404632) (lf 1400995) (lf 1400995)) (node (lf 12953567420) (lf 7084369475098456277038) (lf 12953567420) (lf 12953567420)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 129751768203276) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 891789697939456012) (lf 1138823)) (node (lf 127005875364007) (lf 7895981166252251250712) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 9371864819434403758126) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 16845766704) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 1143997876691820568) (lf 81369766494228) (lf 15944059559947)) (node (lf 26941189316623) (lf 7084324429206577840156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 123157516910646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695761) (lf 138001863180344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004465157) (lf 139651063988296) (lf 135253218738246) (lf 29139004465157)) (node (lf 93089501971846011145191444) (lf 9371720695450234617886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108003719927611542) (lf 9372026965513663807564) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 5534662808028219293704) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560988180) (lf 1080959575597105168) (lf 9002893910262034235440) (lf 10330573028832560988180)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 137998104985612) (lf 15101321375) (lf 15101321375)) (node (lf 3408169) (lf 882780299661443080) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 108861181181966) (lf 4630683653)) (node (lf 3825606693) (lf 8855247886883911794712) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 16510050422) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 86866250981406) (lf 1062931982679736342) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 8264952078723155656732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097868) (lf 112163071557696) (lf 15034097868) (lf 15034097868)) (node (lf 132507057660081) (lf 936856485035114564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670533) (lf 1144031961552699459) (lf 747687701855387684) (lf 117108525670533)) (node (lf 65424767508503) (lf 7527091324072197799966) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210304249880) (lf 9371954913417183887446) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523620417) (lf 7674512142180183867400) (lf 8523620417) (lf 8523620417))) (node (node (lf 1286173) (lf 12885426192) (lf 134148203937848) (lf 1286173)) (node (lf 12684992669) (lf 954857684640268332) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1130485979371716622) (lf 942181) (lf 942181)) (node (lf 3522869) (lf 1044909887320686600) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3309943) (lf 7231916388498450808846) (lf 4764917767)) (node (lf 11745468587) (lf 9371810764144247308312) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 8855355988668131672116) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855504637150434525356) (lf 137999849816102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988614) (lf 1008913530458210348) (lf 11140792358) (lf 95668115988614)) (node (lf 7583703085) (lf 918820090991411228) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 8855446067257749012544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1044943975603830854) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 1080947480969019408) (lf 9002902910864219226148) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 1144001175227007006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 747682759421771784) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 9127526408) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 14362001424) (lf 1044943972181147718) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 7896161321232462676012) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 81373255860236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899086345) (lf 105557613084688) (lf 1044913185855569934) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 8855392002071987912728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 105565330604086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374758) (lf 138000520904752) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10035389090457605750792) (lf 1144014369366499382) (lf 13959299128) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1144031961552699464) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 1130534363923857512) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900690) (lf 10603446288) (lf 8707800042780114944038) (lf 7896026205551489900690)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1071941932593037320) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 792708304966385672) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 7895909108658213191704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 8855256906177794457646) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 792718756635082774) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 738667308461096972) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 6493920524759159963662) (lf 1204363)) (node (lf 1035927981061849222) (lf 6715398552731947221016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 131953073193006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 16845930564) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 878296495806578716) (lf 1098959680724205588) (lf 24740957921293)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 8855392018564662329398) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 138002668585016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516071190675) (lf 963882476215304227) (lf 135253889826896) (lf 99516071190675)) (node (lf 99517816152213) (lf 7895990176750040891422) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 123159664394326) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 6493893499862860808200) (lf 2089087) (lf 2089087))) (node (node (lf 84122707067016) (lf 98960878764048) (lf 9002902917461288992816) (lf 84122707067016)) (node (lf 532541) (lf 7896026213243641315372) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 9002893888271801679880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 129751902421006) (lf 11074084997)) (node (lf 7046897701) (lf 7527091320773662916632) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852103) (lf 7527136372163099492404) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 792723704772952100) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828892453707914) (lf 963857187447791646) (lf 96768029491236) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 7527091322972686172188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430988) (lf 116561118134336) (lf 131956429430988) (lf 131956429430988)) (node (lf 8892402629997261095088) (lf 1044942876092203076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7822122132367603810436) (lf 1144046255204073539) (lf 792723698129174564) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 9371765731446508404766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 7584096321) (lf 675614714654539784) (lf 7584096321) (lf 7584096321))) (node (node (lf 85837127663780156267462668) (lf 1144019866924613648) (lf 7674737355146901635140) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 1144008871808401452) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130494775464869902) (lf 1925349) (lf 1925349)) (node (lf 3473719) (lf 8781695088973470040072) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 8707655914397899292686) (lf 11208302727)) (node (lf 15772016811) (lf 1008889885857742872) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 139650057355316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 1008901984982138926) (lf 135251071254566) (lf 44531361898509)) (node (lf 7583703057) (lf 1080949679992668188) (lf 7583703057) (lf 7583703057)) (node (lf 117112149942421) (lf 954875276826345544) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1130537660177088582) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 864776894657298448) (lf 9003056033251550101540) (lf 100615582834823)) (node (lf 4362543159) (lf 8855355976573503766558) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 85221278416904) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 135249057988616) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 1008922871206674448) (lf 1062963868517204048) (lf 999903581552459926)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1130494775867523092) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 90169349013516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 83572078723204) (lf 116553870237712) (lf 7674521155976508391444) (lf 83572078723204)) (node (lf 97318390243469) (lf 8855446045267516456984) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 8855301946572114755638) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 1130512369932877872) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 12885450816) (lf 15972810808) (lf 10134659219)) (node (lf 12148170899) (lf 8855401011470265925660) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 116561923440716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 1130537662861443182) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 810742494416699408) (lf 8707908129171172032550) (lf 1253401)) (node (lf 2056381) (lf 9372026940224896368670) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1130538755527983112) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 792708307113869320) (lf 3490077) (lf 3490077))) (node (node (lf 810742502000967812) (lf 6346391613663047041048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 7822284274044454305838) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130511268676403222) (lf 7449944167) (lf 7449944167)) (node (lf 3178833) (lf 9076536751577721241612) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 8560081960708442816524) (lf 155655)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 954858784151896110) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1130537656955863062) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 810731500307120152) (lf 108861583835156) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 7084261378811794538524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1144014369366540342) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 1062946279485440048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1080969471201927232) (lf 127556503011396) (lf 1220629)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 8265096220299510841420) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510779624) (lf 6124949611188743929864) (lf 16510779624) (lf 16510779624))) (node (node (lf 48932092846103) (lf 1008900880973791248) (lf 891809487940681776) (lf 48932092846103)) (node (lf 1466539) (lf 8855220876281263800364) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 10403020812) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 936823494652919816) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3375457) (lf 675618015336906766) (lf 872488965)) (node (lf 7046750245) (lf 8264925054926368129048) (lf 7046750245) (lf 7046750245)) (node (lf 12027736542807803314182) (lf 9371900848231422787630) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145189) (lf 1269848) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000834017446539126980612) (lf 963856087936163868) (lf 114359276273686) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 7895990175650529263644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 8855446061760190873654) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 138004547862584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321931657349) (lf 15033172035) (lf 16509747288) (lf 86321931657349)) (node (lf 1098981675319574692) (lf 98966650126366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287332425) (lf 139654083887216) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443547838) (lf 639585919782993928) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268868744) (lf 1144013269854748688) (lf 1062957271447273528) (lf 10268868744)) (node (lf 499757) (lf 7822284272944942678060) (lf 499757) (lf 499757)) (node (lf 123709958095056) (lf 1130531059214909452) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 8707754990291166740488) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 738668407972724750) (lf 11074183301)) (node (lf 7046897673) (lf 8855256894083166552088) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 12080185396) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 1130512369127571492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448974183116652550) (lf 864785690951942188) (lf 127554355527716) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 7527136358968959959068) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 7896161332227578953792) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 810731499300257808) (lf 882795692824231972) (lf 1237015)) (node (lf 135801968418967) (lf 8265006123018195828766) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 698140414741495816) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 90169080578056) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873428) (lf 131948912115728) (lf 1044942872669519940) (lf 990895282651873428)) (node (lf 8523341879) (lf 8855355984270085161004) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 882790748645785614) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 78074720927756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 882783598196326414) (lf 11208417415)) (node (lf 26941055082509) (lf 8855355973274968883224) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 8265105214304626065460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735787) (lf 1062940781927301158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 1008905279020490804) (lf 11811881008) (lf 44531361882121)) (node (lf 132504104607917) (lf 8855355975473992138780) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 15033172040) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1062963871671484496) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 1080949679992307728) (lf 936839987327336486) (lf 118209782145171)) (node (lf 3825639449) (lf 131951999451166) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 1130512367248523272) (lf 6510321693) (lf 6510321693)) (node (lf 3408145) (lf 9002749773083725561864) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 1144046255204073488) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 9372026947921477763116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1130512368053829652) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 114358605185036) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7305793435686459179020) (lf 1204357)) (node (lf 3691307015) (lf 774702703623634968) (lf 3691307015) (lf 3691307015)) (node (lf 97926681115941660810297348) (lf 112161863598126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 11141341222) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 10201096216) (lf 135249863294996) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 8264852999531353325596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8855355989767643299894) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210993) (lf 1130537658700693552) (lf 7584210993) (lf 7584210993))) (node (node (lf 29139004497941) (lf 589891) (lf 13288276038) (lf 29139004497941)) (node (lf 64324987412501) (lf 7895981169550786134046) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 9371909871923351961676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2015464) (lf 7674476113383164837896) (lf 2015464) (lf 2015464))) (node (node (lf 48932092846089) (lf 918829986595848208) (lf 882802289893998640) (lf 48932092846089)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 792718755963994124) (lf 8523603999) (lf 8523603999)) (node (lf 3326245) (lf 1098953083654176776) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 96766553096206) (lf 1409392645)) (node (lf 3825524745) (lf 7527082313574408159256) (lf 3825524745) (lf 3825524745)) (node (lf 117661100425350) (lf 8855446057362144362542) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943819) (lf 15838961772) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 810734798842003486) (lf 135249997512726) (lf 95118293049477)) (node (lf 131403519221903) (lf 810733699665920028) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 1008911876090298432) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507191877809) (lf 138005219033144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 963886874261880899) (lf 135255768875116) (lf 117108257235077)) (node (lf 31339772796967) (lf 9371756724247253647390) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565960) (lf 9371954912317672259668) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1040481) (lf 9002650693891923230728) (lf 1040481) (lf 1040481))) (node (node (lf 1302683) (lf 12214255632) (lf 1062963868517138488) (lf 1302683)) (node (lf 12953559197) (lf 9371810775139363586092) (lf 12953559197) (lf 12953559197)) (node (lf 15101296848) (lf 1098963530625744908) (lf 15101296848) (lf 15101296848)) (node (lf 3375413) (lf 936823495189987336) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 747675607227482126) (lf 1006706695)) (node (lf 3154485291) (lf 7896071238244798824472) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1080962874132201524) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497500845) (lf 792724804284579878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86871016292486) (lf 13087637548) (lf 11140530214) (lf 86871016292486)) (node (lf 62125695688721) (lf 8265006121918684200988) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972254741) (lf 8265105220901695832128) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1130517868967493702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 954846689523597328) (lf 891802892078989348) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 954849988058873886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 107761266884616) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850382935736334) (lf 1080976068271767568) (lf 9003083072441500418116) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1130517865209397262) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 7305550241306580729868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3506559) (lf 8560181040999756775438) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 131951596797976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 9371954894725486215220) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 1130537658029604902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10035389073414974177288) (lf 12214362166) (lf 135251742343216) (lf 10035389073414974177288)) (node (lf 131954281685166) (lf 131951865233436) (lf 131954281685166) (lf 131954281685166)) (node (lf 1098999269653250196) (lf 1080980466318344264) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 138005084799064) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145159) (lf 810734797835190288) (lf 9002893904764476096550) (lf 118209782145159)) (node (lf 516139) (lf 8855392005370522796062) (lf 516139) (lf 516139)) (node (lf 761933) (lf 1044920334828765192) (lf 761933) (lf 761933)) (node (lf 3375385) (lf 8560036922513145774088) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 702645109585575960) (lf 1466531) (lf 1466531)) (node (lf 106115624304816) (lf 100067235512366) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 1130533258775068692) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 134149814779916) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1044912086343942156) (lf 1204359)) (node (lf 819750800901554310) (lf 8264916047727113371672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840311429) (lf 116559910174766) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 1269816) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 1143997876692082712) (lf 1044916484390191124) (lf 24740152582155)) (node (lf 61026184060967) (lf 774704902646890524) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 131953610063926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695729) (lf 108862053597240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 13690830883) (lf 13959364688) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 123159530176596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988168) (lf 1144009971319816208) (lf 891809489148756016) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 9371756731943835041836) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 882790748511567884) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 8560172030501967134728) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 114358739402766) (lf 4630814725)) (node (lf 3288637449) (lf 9371756720948718764056) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 7527091336166825705524) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 16846340214) (lf 7315742765) (lf 7315742765))) (node (node (lf 774704907278172292) (lf 918821190502998046) (lf 8707745990788493377558) (lf 774704907278172292)) (node (lf 8781442908838841073806) (lf 8855247889082935050268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16107839692) (lf 7822338327135587500096) (lf 16107839692) (lf 16107839692)) (node (lf 132506789224625) (lf 1130517868833275972) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136348821) (lf 1144037461594194016) (lf 8560036937906308562980) (lf 117110136348821)) (node (lf 30239992635415) (lf 100066161770526) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 9372026971011221946454) (lf 778333) (lf 778333)) (node (lf 925793) (lf 8707529810309797806088) (lf 925793) (lf 925793))) (node (node (lf 10478020865789331144716) (lf 954868679756480528) (lf 1062977062656868408) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 963864884029227052) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 827427) (lf 10403037198) (lf 827427) (lf 827427)) (node (lf 3359031) (lf 1062924286098604040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 7674638246268285353998) (lf 4765048839)) (node (lf 11611234443) (lf 10201137176) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 117659824472116) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080994218401956012) (lf 882796796832153638) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 783713206178758790) (lf 1080971124496269356) (lf 127554489745446) (lf 783713206178758790)) (node (lf 35737416605713) (lf 10469572636) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 9371954901322555981888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1130531063107223622) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301511) (lf 1143997876691730448) (lf 1062939679261392932) (lf 87421443301511)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130494775062216712) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 127552476479496) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 15033171984) (lf 9003074066341757288518) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 8265096202707324796972) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130533258372415502) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 666609714423037964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 112163272884240) (lf 1071934784022446094) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 9371900836136794882072) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372026984762366017710) (lf 882802294390292528) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10035389090457605734408) (lf 105557948653632) (lf 720952) (lf 10035389090457605734408)) (node (lf 3557187603) (lf 8855392004271011168284) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1080987063388209224) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 1130537662458789992) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 1008893184392282128) (lf 9002947947960004640806) (lf 7896026202252887867526)) (node (lf 1548467) (lf 9371909846634584522782) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130534357481406472) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 7231916385199915925512) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9371765740242601426990) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130500273559961622) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 8560027917512914272268) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 82472901722126) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 139649654702126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 16845946950) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 85766739353628) (lf 9003074038853966594068) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 8855211860285916020764) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 9371900852629469298742) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161873) (lf 10402594872) (lf 7584161873) (lf 7584161873))) (node (node (lf 117108257235091) (lf 1008918473160097859) (lf 15570108504) (lf 117108257235091)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106603545) (lf 131955757547606) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800687) (lf 639585917635510280) (lf 8523800687) (lf 8523800687))) (node (node (lf 84122707067016) (lf 918833285130780688) (lf 1044931877553242160) (lf 84122707067016)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 6510338137) (lf 936833944040112140) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 9076680864566774104072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 130851414065166) (lf 13221568645)) (node (lf 7046733833) (lf 100065759117336) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 105565196386356) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 90163711868955) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 1008913529518686238) (lf 11006312484) (lf 918828892453707908)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 117660629778496) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 1130531062973005892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7822230220957885309074) (lf 702645106632753168) (lf 1044925280483213348) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 864777994706092062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 698136016694919176) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 112155286896656) (lf 891820484265033796) (lf 103914386137229)) (node (lf 4362592287) (lf 112161729380396) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 792718756098211854) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9003056017858387312648) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 1044913185855307790) (lf 13355786375)) (node (lf 15771984011) (lf 1080947480969412632) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 7896161325630509187124) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 1130517866820010022) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 26939175854089) (lf 1008913530592428078) (lf 11811618864) (lf 26939175854089)) (node (lf 62126769446929) (lf 1144000075715379228) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206597) (lf 963882476215304264) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 1130538759688732742) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 85766739034128) (lf 8781713118765142343716) (lf 118207768879239)) (node (lf 35737953558553) (lf 9371864810638310735902) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 137997836550152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 6125057697579801018376) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 1080980466318344208) (lf 1098992666073038928) (lf 999903581552459918)) (node (lf 17114325167) (lf 8855401020266358947884) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1130500273425743892) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 91268860657676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9195012228) (lf 123151745310736) (lf 675621313871790100) (lf 9195012228)) (node (lf 130304007577765) (lf 9371954879332323426328) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9371810780636921724982) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 1130517867491098672) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 954868679756505152) (lf 16375513144) (lf 14161191059)) (node (lf 16308936883) (lf 9371909845535072895004) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 117661435084876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323383) (lf 5239505895649074839560) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13745439023113) (lf 864785690750451728) (lf 9003056034351061729318) (lf 13745439023113)) (node (lf 1564851) (lf 7084333445201925619756) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 698136016963354636) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 8560081958509419560968) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682631049378) (lf 6420178589958019465240) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130512368188047382) (lf 7047274567) (lf 7047274567)) (node (lf 3211601) (lf 747674507715854348) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p29584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1952212c7590f9a1fc41fb8424902b173433c45b587ea06342da47dd83d64942375c6fb06a113be0cd808089d713ac2a284ee8b6b133c01a8531102a206442d88250fba215420785b50dd54c2637d8514883f0ff420f4763884e031e06387630fd54c1e2be81c4a60b16f433c5303870e0aca247c3fd008a123a980c7dd099e216c40a8534a5ff18ac32045cb85564a022e4c5c90b96008a247c48f0839123624684830abd4bf6283855ea5f7181421352f98cea4bde37685d2a5eb0144303483390b620cc2dc46638e3e198a956d2ad00f14bce3f78665104a213a978c2970cc94bbe3168678a5db1dac3c152eb84ba0e4a956d2ad0fb94ba60df8142a5cf00b428b421d83d60872303c3f70c0e13d421452e5855a4a02971c3e10b3607722f0c7ef0bc2188a970c54f09211786412883e85030a040df92c48a2f0fd42f084cd081d145628a854d0a2d49ae035926aa5bf130428952dd8d8e17cc2e9467d899e103a1a9c3fd0cf90d461a8837f06a54b6e01c92228ec7214c3b14171801e002c0b852d9801605ca216c3ff08594b5e0328430865b1bd437b817486570cb41bb832aa5ab15d42c885a6a4a301ac92852d3825615f427452d18a92150c1ed8726a59f00e403d8015017505e60bc9085031643da0bcc189031e42220bac179002e05d2941c6f725054b3696692cf218e08ec87c52cf847e091c85f52cd9eae3d3411e8f46a59707a402181fca4270d9c1ac8363147104ee07e813a8cb7007405592128caf196c2de8656a59321943d1c8510f454b1e12782a4840b17dc10244dd89ba157a962c089016d4b0e1eb834aa58303f40b952bf81fa0502911c089017516be0d792230abd087e30e821e8b5b16bc2a185ac90db21b43ddc8570f7507260d681c8a57b022405c52bb8112033a95cc1ed04ae008a95bc3d107d14ad600c85d2a567182c213c3f7084d4ac617d8392a55f07ac30c85d2a55b216c3ab4859a54e1ff23f3c7e710b21d52955c25505654aa6431880790ae201a3c6c1e30f1a07d2206c3f50819108e1fb8422a54f21643f350cda19a4a9c86b8221218d4a9e11c822d2175433685e90e9044e4332952c05b00f94a8e4a88949029e2502364c7150d914a861fa85db08961032364c6c90abd4a7e94f80e901b640da94fcfc701c63f9a94ec0fd027902fe2cd83e10e5102f605e800d017d4a6e25280f2a41b0f6490652998e26165c3808726a52f06ac1e2814903a54a561ea87130dda1c9a0eec1af03b94a4e2c992918e260f54394528f8a021d343c24cd796f61cb45bc43f394fa1cb453f43f187e2335c3968cd487e31ce43988d38828b29f439c8a50827f04fc0078144810b0fcc1ba83f08107021400580828e83012420d4021898e008400b85130a22186c218473f80121d0439f443380d210ca918c7130dda1c9c2a686ce8ee70b84918450d90ae1dca219c3ff0a1a186c219528d87be1caa945c5e908314a262f58628a50f07ac10d528583d6187c10d528387b61c9226fc6af0cf5136e26d84df0abd4a060f58613043549fe2bd8496902f0bec1a647458e8a205c298472b8e261caa93ec1eb042d49ee1fe81e90096008a6edc4850d6a12e23dac4c10abd001e24286b5096d000600380010f691db642d876c909321644244dd99bb637642af52798bee012c20e47e3904a1f8a93bc6b705dd1ed608c87b50a6149d630892708f1f133c52c474b8e961e3a048c1b3012121364268816a4e7023c067442f87fe10ba938c3ff086149be30b861f056949ae1ff926a8f0316245e74135826a1e02936c713043e186430e872aa4d7187c21852698c3a0872933c1eb043d499607e8170a3eb15e48fa5263876a071a09ac86b104d048e09a81230045498608f812f0045497e12a82b8838f15f40e3525d87fe10ca92dc3ff0c3e10ca927c1ad249d49660f5861f043d495e1d683eca4ab1304276524d8fbe1d7e429875ea48f06b4926484590a621123dad2470ed91d4e3a987b4a4a7216c3ee52518c3e0872408c84510a61f7a405c86b1015203e3b588288f3f21843cf474d8e9a203a3dfc811105e1efa927c57f249b0ebc0e4478d8fc620943c6524b8a6249263ee924790b620528fbc57f23ed49163d988570ef1490e0ad81a48e4b1c4c39252418fba216c41d523f835e06cc067523d8f66215c431523b84aa0ad291cc1f3217d48de2e385cd0ce948d62dd85bd0ce948ce8f98866a4630eb41f4522f870e0af2916c0b1039148ae0f681ef072548a612a828ca44f0de415e522580b201fc00680cea4230eec908474f8e9e1da407947778fa21dae43087768ea31d443b541df8196077a911c10303b91ec643087b0a44312fc280521f816607dc147521d87fe185c0348430a4370bec90cc25507620e4a90bc1a90ae606e290ac3b3025247aa909c1c9038a0ecc0a0521185ea0cfa907c131034d48360d7815903b919f62f9841e8cf719ec2e2867ca417031481740d381a6005406a47d78ea61f5a3d5c8510f551e9e43587a6a41303f40115207835e077a902c4c109d1217e430885ea407016406752018f9e47fe4358780a3fb21bc3c4c82f0f1147ee1bb834ca3f30eac1f451f7835a02d48fac3b5039147ce3a8877ca3e306a404e81bb23df03cc8f6c77710c21d9a0e3c1ad0256071a8f5c1ad038d47a60d48567073606e28f3c4610921) (ReplayFast.packedGroup 6 0x4d960319364a78b164c31953c380ca486a430c06310c14f063e1879d04e920562e38814a77f1aac31453bd808608029ddc5f503fd4ee63068628a76f17a431453ab8bee4eaa9dac599240d4ba602092e8a6ff17dc025937ea767011c2fa832304054ec640684fca75f011420d53ad85560baa9d5c04b083d4906920840ca75317a441a53a780964e02993c049264d20d602288348f971fec3e553a580d649d29d1c06924e94e86308928aa647178c991539f88c213229cec6110c514e6e17d834ea733019c9c05397804e03649cac04f25ae1f9e3f38078a727201c40d53918bea080a9c7c2fb07ae0d3a9c6c5430a254e2e1d89228a71305540825387807a01749c053858bd608022d3c54d0b4d4e0e37084eaa703184c2f5937f843a4a1c101882f04014df62fb8202a6f70e0414653798d6e18a29bbc5f704014dd613e8200a6e7496c27b87458e8a1fb298bc0fb010e00bc1fb931724b54dc601e81fca6df1d243f8842aa6db017403d536b80be01fa06ac2ab01a94da601f807ea6cf04a424dc3b30afe47aa24ac4950a8e126a9a5c03526954d96158861924cd21861588860a6c7176c9a992dca4b7015492d5361806611bc9ae479b8f461e6a9afc7c710514d7625787ff0ffa494c953930a818f014c96b8299018d4d6e30e9286a6b309742e953579076188a9aac5e1084d022e318808b04c14d3696e846f26994d4e9208622a6a30f4c1f7522da45a4b72926c5df010e00cc13580a7249a1032950c46d25414d3e950934da45a12ba9a5c4cf08154d260a48c928a67181c27a8532a68f48dc38153458b42430a9a1c5d70d2a188a980d3010cf94d062ba84e6a67f0f8499ec59b240d4cee0928104a5bb00cc96e533996662d440a48c82966705340a58b32a66f00fc99ac5e908394cce1d791eaa6630f4c0ec45338fda2134299532f85fa0412996cc19029e2fba995c05d00fd4ca602e886aa45b20043ef50a18f1615020edc59503b5216e924922d10b6339486090c509ee4282993c4e306a5492602f842e90af017c42b522da492017c91653258b360782924d24910ae48b691690c2a493430c992805f24914c96861842f2491391e23180909c8b3914723855ea64711bc206530b881a16c421351498d4a18a242dc85b260e00e498590c290b7016c8a48857260e00fc42d90c2a293430c983803f00724524985c9c122a340ac06e8fdca293016c217914922a2112c8a248598bfe1a842138859096147ee8fd83eaa60f016c03f52dd88de4a82936c7110d8e1c3a8a4c43f086a4522928c5ef08394926863843f218148b6862843d218148461ec91f18b2a481a8a7c579038916ae2c985770b55451e2a684e890d70ab4430c619250d216e42d914f086a451a42dc449087a451242bc61124b9035603080d490a70e948f848518c0a199241bc1eb24d920d61fe9248904b00e403d482380b201ea410c60d2615207e34492508fb30ff496e41b9835206e20e7c1ab039d07560d581d483eb15fc91641e383c607d20ddc1a9037506f60d481bc836f06a40db440987ea1022205c3f5081510461fa84108f9b0d5c90841d78356075a0e9c1ab03a507460d581d084230794108442987ee10a20efc3dd03bd10ae1fb842a8cfb113c33e47c18fb21f023c5c7d90f151dfe3ec877e8e931f343a447598f9a1d623a3c8250e8d1fbe41287ee8ec320943b047fb90a21fea3ccc8510f311da642887688f67215c3d9479790ae1e5a3e3c8610f8d1d0e43087428fef21843fb47c990d61f223dbc86b0f6d094e42982529003214c400475d90b61d722dcc8370b71207641a85b88a83208c2a0481b903e15023e5c8210a811f2640d85408f8f20742a043738f960dca3e2c7c706e51e6e3e483728e871f141b942538f36094a004c74300111d1e3a380088e931d2400452fb835a4c1a97ac61708594b5e02992faa567111497a528b87fe4b5a102c1e904094a2602b92b28e830ff43a0477387a21dca8fac3fd25151ca630992888e4f06b48fa410583620412367c7150d9d09860f682608e471c4c39146338e261c9a233c7130e5108660f582188803100423341c3835a070a0e2c1ad0389072e0d681ca840707a410141ff83d207fa100c1e90401106e1fe841a89931c5c319430583de0c12201c403099107f60f481fc83b706bc0ed41e1835e07820ecc1af03b110761fe841c88330ff420c526980ce49a22e5c0630b954a661ed9298817f1c4c05f525980d6496293cc3fd24f14926243841c842f130428740d583d603540ac82168edb054401145b38b661992148c6c70e05046641d876d0231086e02e81eb0556086a145c28b06f20a4229ac6fb0e19145e28b92490a694c8634186228cfb00d433e531f803a02da98ec05f2437185c938448f8bde123a417c3d724351df63be8373105e1f2a3c8c7cd0f214c6e2cb928ca63301ec00680d0a4d307ac1a49268a62f1cfc3f4465b8afe196a402c861100919f61fa85db0cf94c4e3bb83e6a4b70fdc98944e180d6496a26ec4e109b9103e1fa840ea62b17fc213421f80ce07ac1a4821ea62713dc214531180ca497297ec50b25f94c3e2bd84e8a61b1844218c3ff00be10c2985c6ad0c51210e42d88429097214c425525184d6177c23992fe90ab164c2d547c390d61f0c1b9481987aa0fba212c42500f119562f2862d0d4a)) (q (ReplayFast.packedGroup 6 0x233a6d4d21b048a3b52465c2371195363e6c78ecd08ae3b426c7c441088a3b8246dc6391729232e46588d7848208ac72948cb84822274306887306f60e3414692871c82232c3348728919f11cc92648cb80260dec1c480470bd64f6495786d90651232642387e30819231606782b89187230c025803f1a9d230e6b0803d1c8522761c68383113a48fc15c489d913a230c4628d4f1cce091494386131c912316461889d1cce08dc11c92870c2635ba461cd870a961574439803f09320dec1c6828d113a376401f88c51186390a462c03f047208845df84731d7a4a0472b489d8a9615740d981b124f61264439803d06f60e34146889d1a7608ac6c592870c2609146d2489d84d62274461c473177d22766b0822b1cae4a1c30982451d7921ce1bd838d051a2334465837b071a0a340d88553070606cc6c788d71bb2232446182b503d6008c439889d1b5a23146d2846711b61c7c38c8db30e0a36ba44ec3fd08e6386a439cdd9035a22746d4809f10e5230e6ec88c3036606bc06b81b1036636ec0f588ce9bb33764a5c8da891af363c465837b071a0a342ae81b10706152c0d9849907fa008c0f582b51b7e36ec4618dd911ae36a26ecc26704d6392a6ddcdbb05320a547354dbb8aba154c2a585591b760a5c6ec4dbf836606bc06b4d8f91960dec1c6828d0aba06c41c1854b036606bc7438d8f1d1638f473b826d09320ff401181eb056a393c461829d01ae36fa465c37b071a0a342ae81b10a9606cc4658e871b1e3bc471e826d1cee3b0424c4e779c7a09b40d881b3119211cc73b83fd0046170c20e4ef186f60e3414688cc91af362c6bf8d89052a09a446148cd836206cc46648cb91ae0dec1c6828d036206cc465826904d63624466c20103d2170401148cb86f60e3414688cc919306c40d988c91196008a773cee708e211b46cb4ee79b3e11cc75a48cd836206cc46688cf919e008a760c3fd119a008a733ce67044208dc6aa4e679c7608ac6a748d786f60e3414681b1036636a446b802303d2392c13388cc91af0dec1c6828d11ae399ca5b82211c95235e2ae81b10a9606cc0f5802307fa170424c88d71b523b041008e4a9d830ff476085c10c32099c465846f1dce08e49df8ef091af152c2ae83fd093252ec13488cb297a235ca5fc2391b49235e2a5855d07fa126413488cb297a365c23688d71b3d52f613483fd08e611c475a82391d7a235e355869b11ad52ee2e083fd297609ac46584730402390a462c37b071a0a346c781b1036623140f5802304721704a5dc2011b1123166c7822d1b15230e0d881b3118a230c01154b984d23622a5bc5c1040152d60a581d08e8b13d43a28606a6ff187c035937ea967028c0dd54b18c8619242e954af8bde17b427254ad8b321bec0b68512a9571eec3e954a98e2e18bc2af54a78ace50029c1c139270505ae0b2816b00455296169807101ed528e1ec859902da0772a50c567292d527e1ec815903b1056e2cc815b03b952760e593270929526e2f99327083e526605881ca84f315542a7851284e709e41b58272a92f0e9404e81baa92b12ec24a54938ad61b5438d92a9292312fc28f84d6a91f04a4195548787320b0ca43515b9eca456c1199138a91b17b432985cd0dc9522e1ef82bb8dea165c31942b785760e0415b52fb82564beaa2dc3b328b552261609487849e09d2a30c66f29011c063809460a90b04ac27354838b2652061ef8466a8ff15e490a547d87aa5152a3dc7b70f5d51e60bd81a4a8ef0c9436f93bca8eb187410c54738daa0c62a38c3d105d551bea1385ad28db15dc25b546b807601faa34c3d1287d519e15f8084a3fb163c1e686e923f95196031927ca8c7028c13a546182c20d3aa2fc7b3062d51761ea83eca8b704a40e154598be208022b4c3a50ad21b543bf88692871515e3658402a8ab0eac1f651fd829e1c848fe81d6a8a71f0c3ce8270a8a31eb4152544f80ce49f20ffc5f103fd513637b8632a8971eec3e247ad8f121eb2a24c209053d511e1d793cea88b0eac9e7523da47a0c5aa21c72f16a916ae25985aaa88315d49f7543f875e0fb2a1ec7a523e606f2a1dc3d105ca0fbaa1cc63f0ade1c6aa1bc7b30f4150d63379282a8670db418c453b8a76135a961c2132585191632586450ba550c617a8359063150be1738818a85b0bec194542b8bde107aa14c13109d150962bc9424a84f164c2d454258e4e47ac02080a90236008aa11c7bb0f0950862f9841ca83f186410c541d8cde0f7c15a80630571506e2618104a8331dfc404541782520ca2a0ac4c10a21504e104833ca8230b9c042540f82620ca2a06c0630045502e25b85aca8131eac3de540780d249929a3c615268d0fa61e783e8a80b165490654038c3610b2a00c10f03714ffe1f4838105114ff629e8478a7f7164c9f453f9826e47aa9fbc80709a54fd62bc9332a7e70bd43e153f1861a09da9f7c5910b514fb63e58474a7c74f8c23b4569873e15a405193eb822e06f29f4c5750b514f9e91a93b8a7cb184c10c53dfa7be06429f1c7fb0ef54f8630d8430a7bf1dac3b853dd879e47e29edc04703f94f662f581fea7af15e492353d583fe07f42dd800b250d4f4e2bc81c8a7a301a421753cf879e0fb294dc0a1018a0b140ea929b279b1da43c353cb831a133c01a924b081d4f262f593c7807a0802904c0612411) (ReplayFast.packedGroup 6 0x6cc2e785d10045361e30a86789b0709fca2c4d7f8bd64de24cfc6b7096d25f64be80a3133d308615e82ea978300e403f48c5855e034a06bc2ab01ad21de2c781d481af06cc0d7806301ad21ce229845b1d71216603592848ffb25844c180a313951d8e3b187fd01b203746b447fd9a7603846cf47639a7e35fc0738dcc8d4710fc42c46558bca18348a445c98bca18a2214c0c71c26361c06d80e51b6e01646a542d58bde00fc5e040c7818e384c1218e16818f38ac21480c71c2621cc1c6837b0706179435886290c1a184c2e482b5007a36fc1438dbb071a0e0c15a8b8106f60e0c16a82d107de3002214c8730caa1a8c30c84290ec63b94610821c8ec710a470982431d3510a6063865503d61ff46c48d8b085210fc2258eb08853362c6c486550d46186494382931c262314074865d018e07ac3fe820710ee3ac421485ff00a61d8a43bc1b3036219540f58d830046384c46280e90aba152c06387fd092611bc43b4d839c26362435088730caa031c0f587fd0d46186410e8c21118a03a49a68d829b17384c6c48655018e07ac0d881b307fe008c01e82391c15360e01e8d829b1321cc32a855d0a96031c0f587fd09261a8c30c821d1842384c46280e91d7a11bc4e54c218c3218b42a983831841231632a86a30c3221cc3168553070608744628da518431a9472748c59c26195435188611afe038c06381eb036206cc462803d10f6008a462c2391b111a8e71080c70caa0e341c181b3035e1a8c01e85c9118a4a1a351ce13018e195461086a303d61ff41c6837b050e15742a58493177e360c2378d969b073af411c8e428d47098c2058d8303d61ff43518d8b089636941338e489b1707ac3fe86a31b16365ea5f8d889b1703a4133846f1c9239349168ec09b07367c13390c28d471a8c6cb4c21871a0e0c32a86131c4d26fe37d834e800b11bc002495f8226524a466ce0b046a385a3ffc03b03411ff60d881b307fa00fc011473f937e257c05189808d47099c72146559c26383c1148e16881700f446640c79c260e341c18c21018e35a46d7840b1dd2195415a8e5d052e264232ace131b661cfc3098e4b081730840638d6910e6384c6d9873f0d4a08ac11b8e5d0e52430a063c40b018e16ce70982411b25031e70980c708de16cc20582411d2516ce2058e13036606c493d8e768817031c709838d03620dec0d98d3b01d211bc6b0927b050e353c1338982818f21cc7098db31842399c39f855d0362152c0d9840b1a7619546a7927b092635842d980c6800b10d401984af26c21ffc002875d014d16ce35286a31a05031e6b28435006603a40d981af1aea1a4430280c71d8234fc3ff87fd01ae494c42482930b66103232ace13081616c611a8d5c8817384c733855d0362154c2a585590366102c220844d1d6249ec11b8e448817384c6108daf1b66399c39f81b10366102c6cd8051045608dc6c58d8924f61ca47438d970d024d72205ce131cee384c7338eb51842384c6d7840b0fd620042d844299d8a10a46e345b18d4612ba205cc210caa384c6d78241081510a64308e56881701440d981b124f6009c749822b1ca63b443ab87ff00f2102c3ef875f1b5a370c4308ecc881705f40d981b124f63a4c0d7840d081616c426584291b0613c46f0817302fe37e2768d25326153b367548ec18d2212ba32ace131cce19540288eb584823a5a32ace131cce090474b8e1305aa09041338c211b5e06c40d984af0ffa4a9c21386050caa49ec72046559c26098c6d98c210e7e21cc2ae854b09261954754473f9b5235ba086d2530e7e04342054e679b6649d471548d791ae384a6f2c6a50ca130866d98c211c5536a61208ea2984337947098873071a0dec2f286b11b520a1c73386291aea06cc0d8927b071a0e0c30986110c1e17246aa82b5008e0a5c6a18d7b1aca35842a9854b0ab235ac28784e7099e13d46104e87804e00b46cb4e679c26090470b4da99bca399c91f8e131b520e341c182b910e61ac474392811b753a1e4bd82d5132939de11b82411c81399e7098e671aaa08a46ae4e679bca21cc2f286b10ca61714725c38d0706389e91f82b9250d3796439862d0d4e37947258e269c9f513433a4e4b8bca194a713cdb31c5537966d98e2b1bca21cc353862d0aa60e0c70dc6331bd3183433a4763810e1d8a6f2c60d10e618b4353837b071a0a1c2f881b3036249ec2a583890ab206bc38284e51bca080c1948d830cea069437a86f702f5379630681e900264be26eccdd908a6116475a4dd99ad2112c6b04db39c2609146a54daf81d603946cf4da981be03946bf40c7810e036c0634da1809204ea214c0510851360e0d881ad008e04f2671c62d255d2f06242841c8b9306c40d985c897631c7c6714a978d6218a2439c8731c25232e4c08a97113b027c5d848739c5e21cc1bd838d051a22744658da10ab2152c01f803b09ce157424c8d8304d636bc2398bc11b6637a46d4921b1bc936ce2678e269b5f00fc70d4dad810e036c0534da98aba152c202843709322ec26d0c8cb1a95360e2ae854b1a7600fc01e803b093237646c482391b4a36a47738d831b2e152c2ac8da109ce133c5e04da99b06365c2a585590d5649d46cd8da109ce1a6c21b84cf19dd232e6c3889d10e6232c6d48dad048a48fc6e94dad848a36b475e804b046e39226d6c0e50876))) (q (q (ReplayFast.packedGroup 6 0x73a6d9c56b10be1c6a37fc57f0395196e3b58e2683eb1bfc73141df8afe0ecc6d981f523d6077c32d812100453b9e15a8ec505713b96230846304c11bf61ef87130dfe1bf4770d22b26b20e4a76ac3bf07762ce2768c2cd05ae2e12766c04327093ae61de8eb89d8b018c10e4ec1839247ac02092229d7b08248164eb987762fca75ac3df24bd3ac6389859b07c2481c749922b003e02342e98ea985fe0e4a751c0c503a93a7e1c9922b04b2174a74dc0d3205e3a5e60d80c516c93a4e0ee920700c20342745d20107cd3a1e00e81769d07147c8544e7b9cce330273bc05d24f90b7e16f82d717c51cae2cd83e10e5539ce09b81ca9cd719cc2e94e678e72348a731c6fd0ba5048e2be81229c4318fc7104e5d84b24e7a72bc58d03a9394e1df81d49c9f1dac4394e4d818a392e0a481ce9c9319c49cf4e4584b21322721c04326e939061d98db29c7b053c71dc58d03a538ae09884ea9c4f15cca4b42158ba6389c10a834c8da71b4c4194e278de21be42e94e21814209d270dc09301d9385e1d882e303f209541444e0f81425292334c6690cda174a705c57f293937e61e4929a9beb10d49b0475988b61d6206bc45101ad1a8e07186a29bd7113c980465b801a196a6c9c6e11b2535ae2f98d6a9a8716146a1462d8bfa18b2380c3db0e01257e1d1895e9bc31304a424dd98b1a52d2467c0db119d374e1d994169b9b0e84a0042538bd24de2018c0312645079e0f382529b3f0e946cf49478752251a6e3c05f1781370e30893b69b7f11449734dbb874e50e26d9c57d27f10a0602082808d130f4c8f846658d12181414c862b0cc907d60d681f483bf06bc0ef4daf875e071a6d4c04b26ed081602582049b4b0f4c0ad4d9f8ae252ca6cdc5950b51365e93c848f050d048e8f581c90112048a6c9c2fb026e0ca26c7c56b02220ea40dc4d898de21be4a584d7b8b260f6c3194d758aee35be25985a487330e6416b83e69ad710646b4c57f293535962b6949690e715c44394d618dc213a26aec3b52849356637b834e9aab19bc05f4d4fa51e074a6a5c1d5279a03d26a3c58d0296074a6a1c51b244134ee2cd83e10c6530862a1854d152f1b84a144a4182b20f641a5495b856a0ae4044940c928f15cc0dd491789ea409a46bc4a701e5233637a870a91870f546564873813e06ea3fec3df0cde1c923c7c6f325ed1d8e1f0859b017e18cc33592f686870f8499242c387760b0c12783e706e60cbc14f434186860db41a047598bb64d4c973462d8bae4c82304c6090c5a0914119904c8c5b416c11590508c133c6c78e822d1e51174678d82211e3116ce16483cb054916c600592708a970ce45f7440b8bca2a5a1c4c01b25690e0e2a9838308cd035e0c5878e818f031c4a3811112b5031e08b8113127d009e2429278804b38bc01280271b36031c12382451ce5031e6d48e82804f179406b81e9050a031c00d83890c1e009c31686a525f1009e2058d4b004e3a2c1208ea8804f102c06b82851a96031c46b806b0b62152c01345b19d6a39ea2a5c7290d62363a013c6050816035c1428d4b0b66009c063804d0852109c3f8875900f2035c14280c70816352c46b806300d616c42a58241030637d21c4c3890b63102c06b82851a96031c03388d687130e242058d4b0c26235a1c4c5e501ae0a14063800b0406006c2058d4b03d20e341c183890ab20d3c46b806304320ae431685d30db21b3a142c0430509035e20580d71ab216c46a740d781ae39dc71e40d7847608dc73940259c5e009406b85c91b5e1744304865d0b9209fc6c1800b0d660e341c1923f184117462e4840b1b661c146c180470ba118263598553070618243168e1a8c13172406b8e6b045e3aa22a5cdf91b863a5c74f8d93030a4e5a06bc5c9081635ac1c1854b071215646aa80d71a8e18246a181811aba36cc1a581a304460cc46c185b51186139c2678a408c13102c30440d78816035c304cdb3008e360a06bc40b01ae36cc2dac04b1b05035e2058d431ad6358406b85d11b66360c00587051aba35540d88383071206bc1a68d7b02f60ccc30484f10b691746205837b071236cc194827f27b1035e2058d6b086e17446b240259c5e102c01280d7119a367a06bcd5d1b1235ba012c40b122e07c46c1827f008e010c012804b01ae1ad49d68d4b0ffa013c3b18eeb1d46369475e8deb08a2063c06c80790eb21f949a584690cad1d8e0278873048e37846c98e931d3e062c33e80d92559035e48b800b10d6009406b8762922f365c6b78d55046235723b1cd3b0ec63a6c1238ee48ec71d8c3fecdd3048e370a3b1c7630aba152c24981ad009e1ff47518da51d7a37ac043846f07ea11340c4891715c201e408687568ffb1d8c2ae854b092606b412387fd1b2534ee3b180251ad2230c69d8d7508de35bc3458dd9269d36ce6d78d4f1aaa088c6ae4d9b8816352a6cbcd971b3536be6d7823b045e38ea6d7ce53044a39026cfcea3047e3902466c2471199366e75182331ca5365e123822f1cc5362611e82471a9d23366b7823b1c91172635985c8850b17c414282008b93184c2e4440b9b2e3624707861308161acc2e4440b9b12383c02e8e13018e102c4664d899c2e08a41118d889b2f385c715823d048636267058d891c25362e14e932d1635102e142840a9b1300f46c145d18d6617949ce45cf8362) (ReplayFast.packedGroup 6 0x3da27c1c8690e353e067c187191f01415e0ee8061240d3f2e2a681dc9e3b3c747e580e720ad53267bd8d5f048635c27bdcd5b1cea091c7424f099e3a3c2406e8f7aa98f39d4728822f1ab5531617987428edb18743b64f159e2a4d74a61c3352085530602c807f001a0332858ca0716e60d840a690b082e3428c7a68171254952fe4a391ed01d952f63968d22a97730bc3968c30a973329c3968ca89e933d2411d822f21753d267a482231e8d526ea4d8231045e3d5aa4dd0d7048e3d229efc7191f1d4c661d493df242d4936926949a9e5f0c741c94f2b9e5e1c64795502980b24c6278acf152046091c81454b786c24d72a5ac23d217552ce0318067203d527617d86f70699526e70b8cc088cf19742334caf80e632baa4cc05b02ed524e01c8286a90f507ca3a8724a8a320143b85439801e05daa14c05d26b54c8e2cd9322a803017410e524d87620fb2802d0051efa036482c4eb980760caa3b7c7b70edd3ac61ef8eb89ccf1bdc69d4e179d62399a325c64b1c2d3ac6398924d1d61488628f9220a7f3052419f4eb18e623ac2739c57d1ce54ede2c79296a75b002c93e534ba8ea496493e80670a29414e17d86ff105e1c548295301853e0dc419d4eb19a4a007c758808301a63a5c97b8f16a5f30da41ae8a44a5ef01c403a8a5ca5a30ab41a6524d85c64c04692505d8f461e1a82acb1106862e12829c2fb105e0f5c38b8214a04f190c9cf501d8dc204c41954ee98c2a1c0a75cc6730ce23ba275ac65d25051d8e05f86670ec53a8e3c19360906f308c1048c9a8cbf0f842cd883684a3094432f82a49c270e0414746fd873621ca045c05900c2067a00fce670e623a8c045801f1c26349433782fb1ba60ecc09483250bea1bf400982009c27007c709839d1a4a0b6c76a866f2902160c2cb8b65192a493468e83e7029e4802751c01f0e620cbc398808b003e384c76a94010eea47fc692866f290232542c1859716ca409c0e94e139aaa34926b5c5450aaa1262455c1f106550cbea1a8d2481171ce4691801f011622aa0f7c1ef1de1022e398808b025206b41d882fb07ae3ad44178dd3064a24dc49d87150e2e17d410a408b8e620ec4094808b1ad60cbc6544d6b85c6095470948ab85b6007c3988d6b05c622aa6b5c2e304aa35ac709c3df0cde1ff4773861d247535ae1ce8b0319520d746b583bb262535ae171894710e6024c689864d271522ae70a88aa99f30f7c2cd80bf055e481a468c2e3260122ae709882e8edb018c9434701893a03d237fc3b103f21b7c193401f803e0b0a19bc1ab23fe1e9c19b87c28687163c751432fa90e344c67c92631a5e1064203835d21e10b0e3988d2482af055c3b6426180b201fa0fac39d0eea1dac8f987a70fa20b0a05ac73925ee30ba045c0b50dfd007e7338c1b276e0d0c19788d101a63a5c33582fb0e0210b41ed8ed10cce1c4c45581ad076604a46e9839324560c9404582610bea072c00f81f525a122ae81790350d5e1ab45b290372076509421f88ab0f0523461ed82fb02b23562197cc1b276e0d0c19780d31d2e3b4446883b30252325497c8eb909e21c3c38586a50d5a1aac3708d6b20a6407482a905d20b2415c2ef844927953ae674b8eb8a5f33a5c37a8eb9a85250e2468c0d31d2e3ae4768866b0cce197481786af0d5a1aa481b903b207a1c6482086df0db223441c4824f24e20a9481a87a9087e22ae3b593f8865f3ae41a18ed1276e19742cd83e12696325460d839d28022f3c57687750ed6093c0d487a70f861f44150832f07cd0d0e9db865d0e260ec445582fb07b61c041a192f91d2e034c60d82cd1b6e0e4c5b2824d28a25092455d3ad11564edaa43c1f90dbe0caa9dbd283276d50a6a1487ce8e9f1d3c3c3548581e651663a887a4a8730e745b281ab284a1e1c3c487ab05862f3aa14d1ff16ca50969b08d1ca83b034c174902ea82f2e147138aa8a67b4cf45cf540d82a2506aa00cbcf1c4e2bb29fccadb1c4e2ee29dbc0bf275b3a5c9d65201a402074a9d6d3ad19294c1e0d3930703414eb6069835d20614e7626092d2a6ef0f240ea537583620bf490c528d853e0d161b883448193032c06441f783ee04b4195523f8266526237ec2fb035a0ecc0948dd3064a17d437e8201251a010c91f5361818a0f2472b434387b61c4c0d78a4102b20e4c1a1825700c603429aed03128ca433a9acc209219d4d3e04e8e27290e4d363d1877aa6974cb4a2d533d9c4e2b0a990c1f725793ac605f88ab87c2166c9908eb0915302fc33388ab11521d8a996d20701123a4a758c66b0cce0ec41f0859b035e481c7498eb101120ec432581f9051d4c962cd920c8cb7196c3c1532387264c86903931b811a3a4a408c8110c814c2e090813300454c1637b870ea47f150c0e54eb585f619bc1ef871305c6095490c8eb5283a48fa980c7fd0de619bc94183df04aa3b9a97cc3bd077e2c7a97bc0c516f14b9e2318e92906f20dc031933ca56b0d741f352ad8b764c1294dc093128d4a3e30c928580ce4a1a926c35d19293b861c38379071a3b82918c38706f20c9a064c0c9004548b608e8022a29307742d781768d9f0bfc367505b864e0ca446ac0470401234646888d50ba5414617f86d92461413637a931aa04f053c68e4ef185fa008a775c6df0e113ba61d8921924560bfc2e94e638412413219bc29f066e)) (q (ReplayFast.packedGroup 6 0x4dc90245ed8ade18e438d41f1810a0fcc17580b5076651740f8431f8f120dca0f8c0b5063e16cc53681f1016a0ecc86d83f307da2c7c1bf83cf20b62ce42dd820906c2086486741f1816a0ecc1f685ed018a02d41d990db296653c4127831f0b660fcca708a6d06fe0f3c1938e0b03e21e0c3c38785074e1e7c3d587bb0c8609bc82a8093249d17b605a831f0b6629b4618858f016a0ecc03885ed07d9190e050863f04e517b61bf83cf06522fcc0838149252e0d843c2850d032116ce6e9837f28a90c7e05a83b321b606b43688c1b063e16cc38983d5103248ac15f86a90d6a3a5c94887250a86153c36394f1049e17b445f94f716b6190ca7745ed849e06b41d98713245618d436883c908ce21743808093014239cc2f686f30c861f6424945b3816a0ecc86d85b316c917b6683856b074e1c6a2d9c0b50766436c3688c1b063e18d4a7883f3195e16cc6b480931ce60284062824f058a52cc2f6883705f60f3c82087870f0a1eac3a6829f040e0d34a6886e70d8e051c37d86f91a2615fc32181cb07124b02689cd131a0e342c2c79220906f031412782c52966382c3c18787074e217c3d5871b053e15ac41b4d69818a093c16294b30e030e9c13a879d0f4647fc43281d50a6e1c6a2d9d4b30da229fc50383a706861b843c18db314e50c7e1f980b50766436c0d68fef012639cc2d9871307aa53c4050870116b615fc0e5831f07263b946b484988e033fbc05a83b321b6306c1f98caf012616cc1ea8819057e53c4050824f1d2e119c3b28a6d0e0234022d9c0b50766436c5b28fef0b66028460d824f269e02d48588093018a0ecc86d94b326020bec1e790410f0e1da43d5829f054a081c32e834d0e0a1ae424e807101e94c060628e0b0f0e1e143b487ab0f761c0482ad3011919382e1a18e4d19511c0603887011c1516ce9a780b5183642c41d990db29663fbc1f98be507e602d41d990db20aa1e143dd87870f561da43c1885f012639cc5eb856b1622031436881ad00e203d424e942526022e7c17d9477053e16cc103865d069a1c1435c5477893a024c126836b07261c6c2a4855b08e2125c5e25301829208241b09300a84b0f3c5cf8209296d4d3e1648c1aa1630fcc6578a6c9fdf021415f83f3016a32bc60d83b321b64d3c36c8085057e0fcc05a8caf18360ecc86d81ad0e260f5415d922b1d2e29b47f7824f284a22fca7786672506521c0ba8b39041242c2a12c4670eca43b27f7cb111fde50929a7d4b314da2d940628fef208143b603880eca0830d0c6924fef80e22c0a75ec2c51d6b093ca7b4caf876604a4a2d945506fe51da581d3cd01d9237e16682c5175522a605e8fec85034d3413a41b7840e0d3205acaed1152306c1de83f31da20e6c0d480b529e202741278e27269e06dc3e1877b0e621c6417987a321da3fbc581826f03e20cac140904111be3492455c35f07cd06de1d287750f3a06dc455826e96070e94193832903e2041c5814c2f849e09ba581d417036d22ae08388aa95b716640f048a99d7a3302176c3c30f850516193905b0bd61c4205acebd016a2b3c0a281f58e722c020a2c0b51d7a2b3c00f89f7028a2b6c46f86df0dc222a457a852b01a640e20a2cacf0e622c0a05acebd0da20fcc422950303ea0bb461794ed21be02d481788dd013a3f8496280410072420c7a58189028923765d5873917c502d606080c5267e02d45a341f59d7a2114a8188dd29e2093c162809d11be06a471394bf0eea1e9c65783bd03ea0a9475a8c94995f32bc52848df81824cfc74b48dd908a0fcc5ff88dd11be289c5c28ed1013a302403986df0ec63a5ca5f55039d7a54061618cc0a9ff2eac3988be4a9fb0f4c90354fb8af61242a7cc4ab01ed064e3bc850d032553de1d38dbb25923882a7ac59902da0782a79c3c3079632a2233c3c923fe1e9c0ea82a50b06119aa78c3f3179d53b616782c517c5505e9a6826e985f2aa45c28c2f282e15cc1d4863b1f071dfc7c14ebd8756436c75e54e5813a52faa61c76d069d52ce1e483cb16f53af61d593cf0756517475e4f5f9ed63d7c11e8f6e9d7b034c1f98e9729da539475e927d28ea40c4a6194b2a9df1b7c2e9878f0cd61c92813c667204d53b65f98c31078e30c458f941725da21daa75c5570a92139aa74c09d29cf1dec3d18272a48311cc92054e5a67a32a459c94e38eea0f2c8ff8342a937526c7a690cf046643e2a70c2c905a62e12a6fc61d0e11537625f8d4f8b1a353aa6dd1ed01ed535e2b694d6a9b30f146a54845803e330241ec8451079535e08881b8a977089c86754b980b20174159535d82ba4b0a926c2db05922ffa90bc1112921436e1e983ec8cef186433b50d9802a49f270bc54f015202421f9ce17249a0fcc1e88cc09e2b0ea44394d3984820914115916899af034c80f43f39c2e49341f983d519810fce70b83f319811b3e1d4921683cf131437786d90d9d00260f3800887e7021492683d3079e0b9ca5c83f3040e0864a3a946524fa39dc30980671e2a335c06294ba87e749341e783d305ce52e41f988c51a710fce173924d07a60fcc69cccd72976031475e43f385ce49341e7837f07620304a5e8c311a7208249ae90db06c21a141f990d904fe3d241928059025a01faa6ac4bf1a9d534e03883611f0d534617d834aa99f01c479d54cd894e11e2a65c2c90412) (ReplayFast.packedGroup 6 0x3dd607480eb1e053da67ba916322ca091c7b44f75a3163dfc1188f74a31708cc117918a96ff018403194d0952b027c54a497b92f62dfa778d22b1de20e4a5bfd53716fe0b4c4c6497b85b625eaa9fc20922cd54f6a9f82db2a7954fe4b682c712e554f61648b18aa772c1c1698972a8270f0ca0954cb80ea532a4bdc2c705a225eaa9cc58509f93a1e00a8e86aa6f0b24160897eaa6b52ec9768e3c8287005c005814283af16340a781d6a69f1b5c9a7553387820efc5bd553186ea18caa97c3c91a8d04060d7810103c154b66d481ff25961252a95c2f52a35348e69181710e723302a1bd2cb27b6070a18ad437062954a61d78818aa3b0f14a8e4de18afa3782801c57d039105c680181712a470ebca2e410182020e4aa55c01d2955543e0578127038552ae1f08e67057605da1a3d50f0d9904061a38100a8730eeca555423875e436a99ec6d5022e3ce2968cfe11e9603648174d69801a35a287dc00d0016033a869c03d00f539ee00e801701992c068279047044e417a0b8c1711cf5237611190d282e3400c0b882df875a51720fac3c506b20bd4a11410182021b320b8cb0111ba2c0416f817103ea2b3a0b8c01f02e207cc62c46cd8d9a0c12820ccf901092c06a1c8b01179d382e17a8be3878a508a580cb011c16007c80183d507da0214820837705d60d6499e92830dee4b42580ce0b003e2c046368be32a4605c2820c63b03e643ec0ff90be90db41043bd4721878e1ba4390886d28254fae1d0856d27d507162bf812703890c2e370940e822b06a408a830b037952ce16e81f30c7652caa93c3c70e4154960628d4a86870f2c1a14af5821e2bd29acc35926b1548e0f98be2828b4eec0ff92cb040a4f6c0a25471a8e20fb20e2c0b103891bbe37784c50a1d54867be8f7f08863de2973c54f25cd547e0899490aa3b1e143dd93f8aa37093c1cf8742a6a30ebc9a853f985ea0d6c9fc551987461c6a18fc2f5063d545e1ad8318861b1e7c3a1830d04e106de3c187870e861eac17981b7053d54561ab8e8aa9570d5ca5555138be21942a88d2ed26c1543e00e801701a1543637a92deaa170eb49e7550986b60cfa9f9c3c327e5541e08384eca48b49146e6550587860bd43be544d8742043ca268dccaa0719741515473874252ec9229472aa030c0c1a6431785ea0c5a148c70f05221c42a7ac35b0629235e16788d68e43162c39054c38c6a1b4438d4af582262bd2a2fd2810e1d1f16a2f87c4a93f045c7ea531f81a63f1a974c6110ba547ee1bb834ea1bf0c4486f4ca781821e6e1ec94f486170c44185879b04dd1d26020931f25d104561cf811486e30f3c37b91fa832b06543bc430998f61ce465341158eea1dec3e187a306e20c24137410b821604543a44a41a93e0564a618a40a9ff1b4438454f184260acaa77c04329db17ac101417182e252ca153c03d04050a8e153836f054553a637d81610dd6216428a54e78bd60a2aa55d4ab0f9951ce08b9472a9c31b7436b8e6aa9bf179c37254d58c263b12a55d4ab07cd52fe36e8710a97b1ab405f54bb874215b408b81b89c7b0f1471e54b782a20c12a59c09d29ce389a99ec01f18722b0c6538b9f267a18ec0f994e8a8ef012c9be544d8ef21ecc18a5423829e163419f942303a550e600f8c58a84b509461c836318f550961ac835d18854ef6007801700f54d3e36e85d29f0715cc1d48f83128d4c8ea5d90f8a603010c0208324a5f303847a54e6b8ce239aa961c905287202ea82ac00b02793b9694e8ee4937f0ca40238326920b005400580ba9207163c1e681d290ef00e49954845879a21da0a2c57b09321554276401fa60239ec0a2801f1aaa4c04a8043f387664bda0b8c63b1a45051697c8e7b003e05c4a1a884525f2007c0b883d705f60fcc69289bf003e0bec1eb83b3035a3aa41f983d705f6240c4828ed1028926fe96194ff20aa1cc42c783cd159e389c3ba91ff1a8e074c6678147137d211642292f9803e05c41eb9454a5ef04a40f8945a8eef1ddc1cc4171a64605c497c808325ee3d32991c84502e3007c0b883df28a905c6980817116f64b0e3988b4682e34c04961817119521cc463d4171a5f241540a4807102e14be697c8c7b06c22942980d2c9003d4bae1b090a2a5930f44a2a52c3908a4b0c00f91f905ca400a961c01f07a22112960cd790e3235ca91fc25b0156391a858c3bb07cd4156528873114fd41063b494a495b7030456d5003a97a349216fc2df17560b6466a4fefa79a073a78ec50d0f0924ee31d885c83f7117c24c416982d24b0a099c13303f60caa49bc62529bd241648287311275240e4818731126d07b60f681eb05693c26a11833a9dcb0c9465782008ca717c432947218dd21c82768c2fb0dbe1b6410a4ea98e2e4baa74dc57b24093a5e38a8ea89ce70104021832a9c170b4c16e8be29b670ae4159861904391ed62bd87b49ad3002c0684d138e622dea683cf091e3a0364070900296b715fc1d9923e91bf131c2af48bf8f0a065628681948d8f1b842be86c683e332bc9de8324816b0f6ca26401f83e222fc00f88df07e602d45ad8d070e020ba497c90de9a0f06b41d9871307c20bec9914caf864a17d41944b5b83e20fcc38082e91d35237e6928731117f07c4660485d874e09d441bd2c90e351f6618f83428e033b4446f8bfe8df3163428f94d48d8f)))) (q (q (q (ReplayFast.packedGroup 6 0x42641b3895514be27e453a8075267942668d390992366035c7c64d118bd21c1433185e90e0a189c17583d10bca17ac6888171239612f48d7417182e2278a8d7d1af03e63d928d7cbc71776262425280751f6534462f4870509d6179431385eb1a2131b631387050bd617942f4802b010a0bac1e889a5189e01d48d784eb0cc631b4688c083007650fc8c1932b219244e425e8d1098db313c4d28c6d095212ec7d951af8e0a17ac31385e50bd200ac4d28c4f00ea16fc3078c6322ee46040418a350a563ee28c0d55b281545de38285eb0c4e179401589a5189e01d40428c6d0952149c8ab91b323ba3ee411184bd0106559c8bc517597762f6429386d523c944e6aa18bc09ecb4d148ab4d118d1a3d948d991af201616842378d109ecb457c111831322f245d42d08c6c8d3306949348517805a3d947c682231ee100b6016823b045e44e2016d141044a45aa015c5e90bca17ac38291e30d3200ac7e18083010a1c142f585e50bd2478c34c802b1f86183c2de86270a2e16fc39b802d05c2556c4a9cd2313ad00b61759557097600b234cc5170bd2179431385eb0b7a16fc382860f12a646049ff82e12aae46e439b872d0e321a644c989e50dee26c4a3a8209097645da943c7e3082146e630785bf0b7a189c28b87050bd617942f489532302555c313873702e1460631d955b0e6e46028c1c4eb1b5e04bca4a954300fd46060b88986930315ec27249538c76020c4a989812306250c03b91810d363f147c0518385ba01d48c14fc58e321a147c78fc51ecd2606041863b141e260416e807123073e0438c86851f1e3d9c1758fc59f8a088c1568f7292a7020c9ff82e112a61cdc39687190d0a460caae867914c227240388fc4a30705c44e2495385c2020c8c095570e6e05c44a9518180ee1c6434286791f891e363c684108a2f189c25b8516a13f1334267915f213e45b601d932aa2bf46ec11191828d1b469c111916c8a2f189c2d6873702e2275a016c02d00ba4a1a016c679005a145c11191af0d1a46e228bd0c30d1a457a016d1810d1a45d2015c02b229645048b0873708a200b40c78516805708ec112802b234e46ec8b584510e6e49a428b818521693f0e7e18f991eca3e3439b803704463dc49348f43030e145c21b8fa709c253ee37d87dc8a2f133428b51e38bca17ac38291e329f6020cab2d5612aca558a8f1c5e50bd61c148f1956922ae46ccaaf8223046a3ee48bc9567234155a62f285eb0e0a5584ab182350476088c7dc917b2ace1c648d155678c1e01749ad85e90bca189c2f585bf0e0a21dc17084952ab612ea8f1c7050bca17ac8f195612ac6088c8bd87ff2acb08ec7dc55638e324562ab0c719236945ee38c917a8fff49a43ff932aa3c7179431385eb0e0a455c8d9955f044608d47dc917923424ca48f1868d096e4772a7dd4fb2abf455c11d91b2a0ab005c82a555b8aee021417586632ab24fbc2d483d12ab6153ca1f84992a861d245e081a6aaaf15dc1d6955d2aae0fb29ffc3ad27fd555e1e79556aabb0eb41ea929307d60b8433c555ba84e4f3c38154fb81063ee28e5c57b09ca155425d94faa393472c38c91c89f733edc38c8fb8aab304f4a2a46638aea198aaabd3ef0e054b862bb92e10b49198e272854d0b51180e3018662a40b15d490255558d9e4bb40e955539b9a4bb46a3540f85f6503aaa8c3df0e49553e308842ca94f159c4b0540d874206e2351c0530d45075e1e281d69c93047ca06425d84ba39226c9c3b31b250e362ba8d9a86f70e84a534025871a009431a837b051904361fa810c92b707b44ad531780a64c5a225cf9508963ed2aa6d1df239611347dc554b9b3e2e628d8c11d2361161e2c385890b0a2ddaaa4c3bf1a8d4dde0629376aa8f3c545504f0f9a0e037c06d80e31e1d551607580e91dfd550e00a800b016d4b4630f85d2a2c74b448b18f1701ca3f1a990c045083940168028fd3a6423c9c0728fd29eff49a42874f539efe3d4c78b80eb206d097e12f84c89f133e248cf8f7d048e4622aa0c6df03f217e2990c0db01be3c4209ec37f06ea0c9a05dc01d001e02ea07fc0ff02793dee1d8828926420a327b4cf691ef54ade1d592b685fb130c17e54c988a6470a7b4d4c9048209147524d399a723da2a9dc44708a646faa9bc5630ac232da97cd53b05b64be29c4ce73244546c626393889f133e2412082431f693e267c4824523613e2e2f385eb064d3dbe2f4841e949f2b4c65d809f137929365278a4d0a46331a527c5290a36293a7b5c3c917ed34e669c8f6f045a090c7b54f6f9a723dbc1148f8a83df0ecc0f78329064e07a4985533b8afe1242541c09f15050bf617e933a824b0494276538985fa4e227a9cf7f01be038c7a9532397f22a8c439898ca5f325ac168953aa45b4c8c85f522b9b52139c19184e4819b003400580cc9d3f0ec474f518b808248b28b4d1d123b6111c7d745ef8bde10628b2c03b245a02028b1c0df01b63c0a872d03121ea03747f14fe7a1ca458c7f380d91ea5458e06e80e11e0544fe02f9137807a01fa89ac13503a5439681b8fc701ce3c5a7bfd02f25f24392545c0a1013a2a2a7b1c03d04c13d7e7b191351efe089c11f8f5ea26b3d8c12382311ebd3dfe7b0823322693d8e7b18f7f044608ec7af4f7fa2d208947c54f63a27e44dc1178f629eeb3dd47f380e51ea5) (ReplayFast.packedGroup 6 0x17a40158319005a04f41ae81e30dee0da43988a8083c70da4523413d827a332c80e938314a601dc1b08c7d0df633442928fb90102016c02e94d0805b04dc38285e50bd217ac313802b1eee3d9418c86e7196200b467790030e6233dc6798cfb16de3d9428f8a5f291e2b741dd873119f6164c25f856b073a0cac08384cd2376078c67085770b51078e0d4863f08d611cc5dd81bd0dfe1dd417987b70f9213cc19f41378e0a17a47fd8f78805b17a418c93830e0a17ac1958137203a132c2f286271eca041c18385d5005a46a48a1873103c610dc22891ad0f5e3e3a0f1c037073a2b742078cfb0fca1bdc367874b190a1dac0f183bb0fa20b441f3402d86321c142f5832b026e40742f286271eca041c38c87311ff633cc19e8a5f15ba1bdc642814d216a4c64934802c8f5f017c040433d99f6149454043198c4e00ac18c8c450f5e0cf431383191ff6313a3d7c35d18761bdc3988c70867b189c18c8f9d189d0c6638285eb0c4e17942f4802b0dce0e8c4aa8cb106c63d944c48cef0daa46a48a184cf0e6233ec67986f70dea32141dd82f506321ebc3db87cd067a13dc11291ad10ae1ffa4c4c73b0cc633da4aac7050bd6189c2f285e900562554275900d131232e438c8f6d06b20c4c63e91570df63d127b6cf65086e11448d58f8d00be51aa65ccf6d06261c648a5498993120d6463e86f719b21cbc65c4f4599a2148465cc66319a926264c48f651e8a46a465c843708a215ec8d68f8f1b8e1262806c7050bd20d8c7bc83631ff71c142f285e91eca183c38c91a7086e11448d584311f193e762f487051ef346a438285e51eca10dc2288f7892ab1c142f586270bca17a4015860f12aa3e7466586d51ff60d6463e86fb19a214748ac91e504460c44ab2917b22da42727fdcf65086e11448d684310ffd3e7638286270bca17a4015895506c63d9421b84511ef21c648d58f8d0e62215c37a90989ef31c1430791ad08623e3a4aac95519960d8c7bbd1a91edb1c648d34f65aac246ca7a2d1bb236a46a421b845108e646b47c78dc72019255636a91c9235214741b1835919a21bec63e48dd993a101c64747ff9f0a13347c746998aea139228bc2231ed912f67bb84371ef105c6ab1822322f500ae25e860f0e0a16fc2de85eb0c4e17942f4802b0a2e1a644aa808302e255a429390fe82e31a6425e87050bd6189c2f285e90056183c2df85bd0a2e255446e87ff080e05c23ffc083229a46a411187ff22dd05c646e87050bd6183c2df85bd0c4e17942f4802b0a2e1a644aa8083097a05c4ab0956304461ffc8bd4171aab23154293851d02e234348b086fb178e323c0f983592285237638c8516897b1c142f5862700561a6425e95590daa313a25ec60f0e0a16fc2de85eb0c4e17942f4802b0a2e1a644aa808311ba05c48019569097a3d948ef48dd92aa020c87288dc92ab55944ef84cd1f3a3fec7a28955200643fe0b890e5aaae556a7a2cc6d1f1e088c7b992691e8a061c0d28a5ea007146c3978cf29ff7133421b84511f5631b47c7822324d63dca7ced56513be133446e852b080e10dc2288a671f5610cc0d249df8e323e748a6823b23512376670863f17760eb4aac93cf189e321436a835921fd1a6628b802b0bd2179431385eb0b7a16fc382860f0d32559446e84eb020e277c80e8daf0cc605c42b28ffb189e2b741d181b90ef21ecc8014cf399f61bd4679500387461c643978cfb0dee50c46424ffb93be198c0b881a5086649a47fd8c2518da1304272857b097a3d947b682231f0d3fee2288445234a08ec8a24c25984a31b411193de98db1c647b34c258e323e747b9843709c23eaa4efc9df12aa31b47fd8a790a4230927fdc7191ece3e3c11181871ee649a47a24c6d94be33cc2918c258cc605c25b7c6f7190925564aa807700e2271a4aac95500ea297a4efc6fb0dea130427285750af605c425e8f6516de277c38c954c96df297c4e394d31909277e296872f1501237667789df00ea3ee446e8a750a4a34ac38c86fb1f1e0d8464e48dd99de23740b885211a561bd463648dda2c2237234cc517005617a42f286270bd616f42df87050c1e1a64041817122c2198c46ed55b11b9273e1d79002931315542a384e491bb2f6431f8d088d33145c01585e50c4e17ac38295590d320f44a1f88dd18c6262417093fe93132bdc4ef8bd9227207cc04e87191ff5237604183d1287e167428b802b0bd2179431385eb0e0a13ac097915f04c201fc99583ad2306550c25d8f65218623744e7863f1311237646e90e48d3301bc313909f16de1a648af4b6f984a277c1648b6ea13f436c34cc085075a0baa28bc02b0c4e16f42df860f010a0afc34c83ad05c2145c03790db22be45840b8909f16dd4586aab940aa2bf020c2f485bf0e0a183c275812f03364dac8ba94150982150c272509f8a2e1c142f585e50bd2457c8f29161213e47325b7ccef184a277c5b784a9079203142c48d4aa2eb0fb49e783d50e05457e38285eb2ab21b548bb509998e21b5469845178bd61794042869905c20eb428b93cf28e91a6634c87050bd655627b2cd11138e127c4e74d11895212946704c6d8e5e34c234cc7050bd6189c2f285e9005602142df860f18da344434c817122ea07cc25d8f648d33021417583d1287e1a648c080828287050ca3549f9a2be458234cc699027e)) (q (ReplayFast.packedGroup 6 0x3bca4e3c83b0c5925566eb8ec300a6176c9aa46778e2e1c4c1568676922b35cc3298d5a91f33a9c1238d728e53194c71845338e323bda249c2410456395219ac33512aa124c2f588dd052a0e3c1c2871311f204f439482b50a6601bc389891519f6272416e94c6922b19844e382c90e3e3a4247cc6250bd60a5438b871506fa0e1438981e90ba624541f5873111f125562f588dd1c65124e35b8493096d1466675866119d10cd64aa803d0a321ac47b1808300fe013402d833492ab146435886531ab617ac14a838f070a1c4c46e87291aee355c15a82970a6730343968c0a8a3314644aa8d728a3317ac38b8715007a3d8c041807f009a016c19a862507110cd60be8551084217ac46e8295071e0e142ab813d0e520af425b84bb0a32124c2ce83351d0214cc74849559ac6177c9608d63052a4ecc6a28d6d0e0a357c6be84f527950a5614a8a7d1c3e35342228e2891bb18349df44938922156c2a48653026e1262248c55b0a92124c142849086ab15242ab8d60852b29f401e829529da51dc1aa88dd1dad0d5653e829528ee00f4a768355087238b21aac8dd1d7d0a5653e8355052a2b740f1c1e324f10a561aa8c6d052a39fc21e8e80852b44dc02e835518da31c402c829512a931c672f843d1cc125566e7843d1ba10a5689b8355070a0e3c02c805d05660a544aa82291d3931b653e913706aa0e141c7805900ba0acc7678dcb1cb639f414a895581c626422a5c691052e30721aac385226e016402d805d003629f438b838f0e2a0e2c0f48c6d1b96396c6ff89551dae17ac63885d3056639f4307829506aa152c76f4955a26e29f402e8e5b04622552636d13700ba31b42218955046239824aaca7d12a931b66368e2d18e344dc02e8059071e0df41c285eb10421adc15e83ed05dd31b689b838500b2154402d81e100ba29f41c7838b0aae0acc6368e2d0c1e18341aa8519066a3a346e08e511b1637da19ac38507160d542a881e1066a37cc1148dfa866b0cd46de82291b890cd66388e551ce239b427d833505322fc2638cd8b04523aaa636c385071e44dc02c805d0566006c38b871503d2174c2f581f91d0a47e44bd4add95ba31b476984351dc531b622484371d9d2b767598eb7087a3aea53eca7d227e2b72620ca7903d217dc5238e6504563a120f1c55b0a9216d40f1849694fb310453c8a7d1d7e07a42fb8a47189f39941178ea4988329f41238233188249ac72c4c4183d217dc5238e54984b18ac341864096df194c73c4add83d229f46b185f7148e355c53c8d710462357a53eca7d08a6113c89f8d6c8f23355c1168d5a84231e441084a7d9c5a29e60f485eb13f129d63578674948f1c5c38a83ff25a1108e27a84228d431a843458e8c93f31c5c38a83ff25d1277e021827d2445194e35a8652931311cc20646538e2e09fc32949559d42110c74c48dd91ba10e42218eba91bb3b4c2278eb28fcb1c5c38a81e907fa17dc2e9478d8bba133423684088bb3176c2ec8ec8847312cc35580bd1fd61e3425980bd1e0608e425980bd0fca12cc05e822d1fbd08e625980bd0fca1ffc11c8fdc9193014c98a47ff80ba44da3f2c6af1fc11ebe2f992048f1b12cc35786ab017a1e34803824120111e361228fe08e973a1c7494699875e070a346c6870c5609b4320466382220654a6b4633875a0b9c1f745d58c9a1afa2e1c7131d6104f609e860f0c5117061f094548a630f54319450b8b2a0f4c0ee450782924a5c1ad88be89e7178c3c644ef80b600ec277440f8a16500a11ad287108d078e13e8da882e3061427b8530826f09f4766402d88e600cc464881e805704f401685e90bca17ac38281370056103c0b884511f86309463686fb046a088c7c087191f8a4d2c7b94171aaca557c7dc402b826e00b401585e50bd61c1430781e302e2500437b84f282e305c48ab822322f113ce39c84318e5a33120f1c137005a00ac2f485e50bd61c14307872d0e72078c218914b0d1a49a402e821d216e1bec37b8cd310ae13dc8e044318e321a1434d914d232a473c111932922dd078e0168137027a17ac382843703c61c64342869b086245548ce91d904464ca48b944318c1e10c20f1c13d086e17942f5870509e6475c0f189f889e704f421b802d0e721cb439b8137005617a42f286270bd61c1426684f322a608d41118313233645c4995808305e200ec0fb84eb188113ce01585e90c4e1c1442b86f50a0e0fc434c8ccc826f04dc09e43199e920b4685f90cf044a3d320f1d4fb10ad04f6016802b0e7232b2016c02b0c4e00b409e8cb106ba321437b873119f504f601683190e0a17ac31385e50bd200ac0f191c909e604f41b4835d0b82170c29082d114ea198c53e42d18e0a17942f485eb0c4e00ac0f191c9063213cc016813d06ba170480e82d08b8734ac80e8a788b83147465186f70e6234da09ec13d0a3a3342279c7050bd6189c2f4802b0bca0c6401681e32392103c918832b0b86170437d86f509e604f4293852b19aa294c2c8819b0b5215142a3851100be4e846e3809122c913ce1ae87311955103e4ef914b04763e62184c57727dd078e0158627005a078c66183090dee1cc4693430986ba132c46e873b0e620c24655833d8aee509a0f1c7050bd6189c2f285e900560c64016813d03c640741ae82d1993a1bdc3988d3083c71c142f586270bca) (ReplayFast.packedGroup 6 0x1c5c38a81e900aa00042f5860d095d010e38b8de480030134101846d08de000477982851b4d00060008055009a080c23787170e2a1c4c02182ab050a17c46c884b11b024abc19a86a285570154000804d040611bc02185ff08da0aac340829512a9000602a804d040611b423782ab0d020004248829504fe3bcc6d58e4313be17d46eb8c6d11910aae00084910e260aac7798dab084648d4721442380860e22101c055009a00042488203084e14bc1c48e8510c2108c732452f85563bcc33b8e650bbe0a5438992352512390c3f48da724a6035a213c0010406124434f8d0287131c5c1c783850e2619d433d86190565080e02a804d0002124414a868104060e24142827f1b4e109c6c0804390c212c4021852f1ca209141308d568a5f010c119822d04c2356a258cd91045a36321c4c2030d020154026800109220a5438b87130d8612c41c484270a5e277c6c682331ec634f2297cdbd04623712213c5db0bfe178446443899de6369c72185f50a65080e3408055009a000414a87170e260e2421386c30962080c7798dd51cca177c06b82af00ae1f6c953867f0c2a3be43038eec8407013414a820289630ab430c867e884f0134340838900aa0004248829504fe080c74284231baa2184732442384523a921c4c05301ba37d210dcdd51b8208b46de42038bfe4d8a02ace3300021244026805504360a5410182ab1de61a2c67442ab8e2e544a10dc0010922013402a8681043601341428001092209fc38b85f10cb2098c155838908de36441218d9487130004248829519b50aae6d38e8501d2001210dc0010922013435c8055852a1c5c38a81e90bd612bc2f582950e2e184c3128651040601547218dab08de336a02ac38f070a0ad402a420388da1a1c68140559cd2152c744404d8002124414a87170e2a1c4c0f482ab1d7e17ac0268ec30ca21a9476389110ba6183c10d8eca809b0aac75f80011d6e1c5c389804d0d021a1c6f48ec6809b080c76386050002108c1558ebf1d6e124414a8cdb096211c44278d990fde022494484271cb2013402880550c263b146b18dfd21a605640674203884618d41558ebf0bd6000475b84910e2e0e3c38a837d03d218342e980130402080c6cc828d08e21ab4490420385563afc2f581e90e2a1c5c30685d30026080c10088611cb20e240008491071e15247218e790456358c86992151ef512c61558ebf0bd6000475b8491052a07a466d84711b32390c73c84b10bf618343098ec71cb218ac97844b18e2e1c54257c9110ba5108e1558ebf0bd6000475b829503d2372425887eb100212bc2118e791c863662258c7170e2a4a2496b8e591d8e244495744af81c61c5c38a87131002212c25886651d8e18342e983358e5e24b2155c0011d6e124414a85ff0556372446487ef107e0cd473c827f26863b0a211c47101ba12ba13fc7170be209fc32c42ab855639e419ac2431d290aae2a88e95048e08c46b18e5900b20aac8698e77241a034a10dc71f19d5068e13e92ce82e3000471140d78066262206ac4bf27265242000ce29066a0a5400080d51d7e35c40288171276653ac6f680d70316133c0d187451d4a3be411792691cc905c619a80d51d7e00046b88e29052a3bdc2668dbf0fb61f84953884d256605c477c8e0124d239941158e850ca629f206ac5ff000238a414a80d51ac608cc1228e591cf231c43298ec71d8618b441c92a72566496c76592691bf9035606a85ff066a38a40008f691abe194c11988f91caa086c75687590d021a0c33b8eaa84370a542ad85490bea4ecc72194eb1bc6126410d8d9481ab17fc19a8e2900020a542ad8549048e08c41218f691ac6355c48a865301aa17d49d98e4329d6351424c8d3d0437133c2398cdc81ab358c6bc84cd18fa3524934870c80030cd414a803d043617d49d982011c5a03542ed80011bc608c41218ddd1bbe194c994827d1bde37c46c2862d0066490206ac295066a38a401e8e2d0bfe3a545b782310486396473c932926da3b1c3168839254e496c96b8dfd01aa3722000c295066a38a471685ff0bb619f43ed9253254e20ec92d86230002108c64e8e55045a1a4c3208e748847108c7574001852a0cd4714803d043617d49c883071c5a176c2ff867d24a620ec31186810fb64a9c92d84cf0402156c2a48243031a00046f5859d0a5e3a44329827d093212e2297c2430462327472886530d2639a2000c18d09ea00043a2421b866a38b42978e29052a17fc34b925b1c0e00f47568231048639bc74792690ca64ca477d936d04363bf234bc2950fde20fc7568231048639bc747865326523bec3168efc8c83194c753452f8a5e38441188e188bb313d4738452f8aae152427285d90a5e0cd4383421b8bb200f414a837d071618b434192d70c5620ec421869703360ca410181fd0b76098c13e821b0c8236042398dc88d2f0e141c5834f1b6a0aac73b452f8bfe38a414a861d24d214bc92d8dfb048637dc994821b1c0a4b5c6da452f8aae10842a88e2924d214442ff82950e261fb43f7884d107e188c64e869716de13342974b6f9d2a3b0c1218b6e8d2f17fc34186971956133476393291cf132ae63e8e18993b49a46fd8243193a37dc34193291c0914be27b8d2d0e6614ba64ecdf70ca6380a63ec18726e531c6357867698db17642ff85e095bb4ef40a04a7d8e32))) (q (q (ReplayFast.packedGroup 6 0x136026911908864432026c455087a4442021c6870c562142001c5e9104100060018e23000251dc02186e127560002021c00127561c44000947706fa0e2c1948131004e020c26587e50bf60a5453c860d0c1e184c0218d5f1d323a9c7508eab1d5e39541fb862b256607943f48ead0bba1b14419404387160e143078613069a010c2a885570a1e355c6be8d671ada0ccc27a8c828087184c3078423045e01447308e71031e1d12001c0030002078ca3b4003800600043f280430b6a35cc75388f9045e3bcc3098e688087013424e871700020ff438a85f700864abc3f2861d0c261c4c3608055048a3bd477c86910345015624e86c10e263a147468e910d42068a026c71700020ff438a85f700864abc3f28613000636a46b98d5b1ae20a143508d3d01d201544ec4043a98e0a5400087e50086124c02640558c9a49e2026c38f070a356c6ab8d710c1a0ad46bb82971809010e31080430f21000e06b804d00aa000c6b88d5b02e2015402680031ae21a54000863501ae12743f285f707fa1c5c38a8713255e187435e8d771afa068e38f8d26800700040018da90c6a0e3c1be80d7051a015424e81a30d860e22001c0011b5218d41c7837d01ae0a3402a849d070a000c35e81a3057230744ec82c91c29068e000947700960ff41c5855703d2016404492bb00f649ec0ab918b0209015600080d7009a1f942fd9477052a188453c860d0c26068c02a81e3a756020c098835480ab359c6ad8d771aae18ac14b92f32511013624e8001009a078c00087e50c4a010a026c06f093a00043f2805501ae31040d1804d0aa2155c30786130a1e08041158e811cfa3a4427a8d1e840315442ab850f1cb639842ec8d1e83471a743438e850c1a3a3206bc001093a078a02ac06f093a1884026c00103c63da2021c06f1ed1000e34a86871de90006101926b040629e40008c4f000208cc1238e548003015424e849100020a540018a791d66010c76c846d19b5010e0008a791d6617ac02a849d09220a5438b87150e2607a414280431b3a3b6c237890d0ba6183c5d88ede8007080c00180d7009905c61168d5681af035c71883ff00aa127424887170e2a07a42f8827f148e174c30b8e8d045a39b206bc055093a12440f480d71d8617c413f8a47040239e206bc2950bfa015434585db0c4620ec92992dd093a12440f48e31050a17c413f8a470961013600183ff00aa12742488717071e1c541c281e91de63afc14285f104fe369c52385d31d0a11bc732861701d23bd415a8297131d000e0018e2d1c3a013402f81e9148e17d43ee861f0a6a4972026c05508da1a542eb8e110c0208c414a9353052a102475084cd01ad000e00183ff00aa0a5438b871503d235c46bb8d630c2e174c2fa8d79009a4d0c41d92530f1a35b2026cd710c02355c035886b1ed1000e02a8295000635c46b185fd009a356c0b88d3d084e4b720b8c0551ac60a5472185f51af20cd46b6404d80060afc7b4400380aa1a1c32e863507fe1274248829506fa15240f4803d00be01342eb8003057e1af40b8846d005a086c0d182bd1b4617d419a8db084370afc32e838f070a0ae442c8c130532086a0b8c2bf00be1a1c32e83ff071e0df41c2854902e2068c15c8859040308b472c41a381124af403d8023023647aa0b8c2bf0c6a0e3c1be828d1b3211c41358bc68007387414a8055093a124410085f5055601342fe8171052a0154001833508da175c01e8687093a12441c5884324a64bfc96e82631b6207f40d18dd301790cd619a878c8007015423685fd0bae0a5477780030812109e929817080070fd42fe85d70c560a54316883b24a61b4c00192a085571a1c32e8635093a15242ab8e790d7a3a3c23682ab1d010806026803d00aa1a1c32e8635093a124410082bd04fa39e435e846d1a050af601e820104c6175c02a8295057a3664238862d107a309215ec03d0402098c2fe85d700aa0a542368c25108605c641d9342809b00f402a86870c5618d414a8ebf0bbe11b40b88e85057a08047218263009a369a15ec5f51dee015475f846d0d0e197431a849d092215242ab8eed09ca133435c8d0882e3197402a849d057e1af40b842ab89ca13346844171852a015424e849119c101560008e2300aa0aac15e81711dad0af62f58a791ace237415e8eda85570154711800105563b5c0008e99084635fc1208e7c88473a64309822f1cb50aae53c8e2d00ab015471182ab0c42000470f84271aee108c7b44427a63a38ca155c2ab0002091c74c42ab80aa388c1558423048e3aaa211c7170e26185c53a42ab80de0aaa02ace230c42108c02a8f6881af3a547508ead0cfa4ecc6f140559c46015434185fd0846035c1238e1881af01542eb829526ae358c02a85d70c6a0a5492980d71a7a390c2fa92c0884701540008295227e3acc769862d1076494c33e8de727661c6476e4335a4a6271a15ec03d0cba0a541c783850ffe098472d8dcb057a0a7460242ab8c423da2101c0011c3d015600080551db2194c73e82031dae090c74c42038ca639f41428d9d0be21c5c38a81e90d62080c6b380e50456396c309887b0ba5080e73e8295071e0e1401e932b11ba396c76d82b5052e1a3c605405583d229e402a8ef30be2194c5238e851cca08ac0b8d13f1ae10156394926b1c2a08b4708404d9022035a000c171052a) (ReplayFast.packedGroup 6 0x49d488a4cb1996232e602c9368996308947ae4cab807e4daa64ec23122010c0e3788303069d31f601594be98e306b42cb84c1091a3782636c4b30b5905de007800b02ed313e2bd8d6b2a0d1d2694186f70cce19ac3b1870a837f06fc3a447e18a361f822d7c59b0b5d1b1600086c498830eac86d4c258b1237e2609c001274d302e0009398803b003c00e4bc7879e205a34ec5750d390e3e1c0838e8bd700049c342a78bd60a9a303c37d0c0d2ec63238e5c96ff00046a84115874a045219bc3c3066d2dbe82b914883bf4d9c0ef4a7d87864a3210ac3d70429043601a810c94f33a1c961475987ae1d6253ac397287129361d38e20948f116ca9d4725878a4fe21c7c38f0e49277e1ea82ba938f0efca8a8e3c93130e84439495f8d4e1ad415b495b81261d3e49080c50e9d0ce619c902c841f043c42d40098412083c004477787761ddc71342698b2651820f5c2271aad07a60f58fed03d23f741348fe092ab162494b492d828e13fa490c58926ed245625f84b092231074273490d8c7e257a47cc6e917c5236e37480ae91930bd4a3948bf80a2443c89384fb215119060b086ea8be3165ca8642d18b12163c692426ba05609b481e41eb83d2432413390ea83d309b413590bc80330dd41a5401185a2004400c81e903d61902168c1eb002200640f482d0815f0bd4a8440a987ae095415c81ad076a0e4c18083030be202a4057802290f7032499f486d9a0e3c3caa28f2501ca3f42435c0a1013e2a82433c01f138907b615c81ed019102e600a800b0171216e0ca86ce90a313cc93c901c909f4fa4372484d8ad61f1a421c3dd23e111b62cd846c907f1bcc339955083df0ebc2bc93d3107e47aa091d20720ae048a00ec01d002e07ba41fc50b00261a22186c30d2a3120f604e8281294117c612a82b3245217c4143483b8b2614c2274c4e91b42139241cc5970e45074e45f81d2906715e49f7482f8af2509a258c56d022e12c237cc14b0df120463d682a290031bec0b08514811309ac05340138112010400947ef8b8a0bec2e385bb04291fb637b8d7a8fd3019421740e1a23a410c0708f5c8fcb03b48f681ba8b5f1c4c1f085ae8fc312fc2c284fe842f164410b47dba28e4fa23ecc589226a168a009c013241104c6009813083df004c0f7479180263a7a3c7c0131de11e36009930a8ec7004c9a741578026055a3acc0131da11d160098e6a8e53004ca7041df8026077a064c0130191170e00985c28e4b004c77046db80261d8a369c01320a5048e00981228cd3004c4ad464580261e3a2fdc0131b11174e0098d5c8abb004c3224215802608522aac0130cd105ae009816a8997004c9304483802652c2240c0132571118600985d28047004c0114119a4e2171420040f9a4ea002c99a40818b2e1bd4391404da75651dc026920f01021ca4887804d1ea203e493c84831fca11f488680e708ae252a07cc18f21e50206026927908fa120c3a2855d00024dfca4d404d802649e4230846308fa120424185552756132ca3b8307009617dc0f487250da60204011916502fa03e417e91b1261e4f4436d910d1fca444c0269111210e174c01785fb02324d0a369c05d0da6017c868823122211c9693c847d090615549d5857b009651dc986910d1fca1c9402c875901ba40d23acd30d221e15542bd947700b61b4c8528187152e25323a2d10d1fca3d4488880e708b22702394c01324f21184a3b85f703d218442e981e708591c9654b80808da7017c87946c5808e4e02360c03f08351af643391f30d9d1a96130885a8d471a8c46d8b8c8d4718fc31d8c548d43184ca00469f9a4230643308d1e8a331464602469d898213920d9c01307ae095417d882f26ea06cc012930100462dfca784325870e0de41924697809636a49c5937c8d2b183c015862884e707cc139468f949a1a3a2f8c0130be2338a349c00f25b11a3e6648ccf0a3e2942345cbdb0a522862343c5930e451a0e1e7939a8cef4374898829d208519d61e986328cb302744364653874a535a328c3cd1a8d190603f8f4885a301fc168462da8e20212311c1ab079a1f6230fc3d50e4900b62ef802c8c0f0e3c303461d9d16552230cc2e11031181e00082888c031d3c0ea438985c20e222f0c18920fd156e2b3855a8a7314e46a745dd810a33e484f45dba6be168a2ecc3e10575175e8ff8e3c8b6b0b2490545078226141a2adc5a3101e0dea09ac1350b45155e1ed86f723f60fa22a5c3c92aa514d61b081f305ea5132299c3c92a4914be8ff937689e71b8471544d7877a0f9a258d4bb2832135a257c3ab2859124e1f0815a89230bec1ed8d5888e310ec7ab446d87c23a4a213c2fb079e0d2a211c6af017d10261ed949c87ff127499d43fd8dca1c421f2c5910a21004e009891087170f4c9da438987a24aaa1aac3e521c50cd62ca83338af216a215ec3dd02b50a162a191ea803708a487b40138026006c03f828485570eb4a174295a31e10ec8cb4037806e13ca142c285052a111421b83fd1e9d0a56142829507fe0ff42289102852b0ffc7a8428587fe0ff4882910f08763d5213fc1e31e29086e171938a84070eaca1d420187ba07720f1c09f27c5068e08386ce82e30ebca1d4131875e048a026c04d223e445c21f910e81af42a42d090a680ab40e42d0903680a3014485284f92229014627b84f5215d)) (q (ReplayFast.packedGroup 6 0x4b8c743803489074e4c26a446f87360d949898dcc88c31dac94d442b84ce203427f44258ed63c52018c5770061078e1fa83f90dfa15c40f1440d8f9611da205c82f11450aa62c681ab07f60fe428f884d05510d461fd83f70dd21412154c80d05510cc647e89df12490c762b9856f11410c469fb881a85530fec1fb814b09fd0a6624e85ac833301c41b38198850b30740628b6684db0f0c10482c9053d099e1fc83fb0f8d094e050824f058a5214526424390ce3132120c60f000508de1bf922e8443088411b89ef022e296211bc10f02262b62114c35906ce28ea110caaf145a044462442158c1e00ac9bc401180221d22009c011002502a600880a88423004443d41ef80221fba091c0110245079600881ee836700440d94131802204c20efc01113f1060e008878c82d700443b141578022055a09bc0110eb10436008874481f7004439440e98022077a064c0110191038e00886da81c3004436940dd80221912053c0110bf50296008855c8113004410a40878022155203cc01102d501ae00884ca80d3004424140638022174a02bc01108c1008e008802280a7150c0ee40518ba208ac11b9044809f456c027917d044a3eea027c23f044e3dc2026c26b1f8d011e1cb89c6808707cca0b40378b2235d201ac59504d23a4a018c5951add00be6d4804709d500b63ee8f7e8053507ca3a8722800b0a140ee4003800644ac00280691eb90016001912b000a014c8654005800a1ffc86e4005800632748954003800a4374001806b2195000e893800521ba00a47ae930d000600b402d90af00a2145488083510662320a016c029226e3d72001c0291eba000c8859127086e4c3488a4029a202010c002c029000a3d74309802d220208ec6bf90ca805b43bc00280fb1eb900a600291011eba038c014908f0006442c0028f5d223a113401791010476432c01680350b9604dc8218ff1009e021c23780790eae494c3ae840d014a16dc086402fa23a3d7407580e10b9643ba016c0051eba00a4847818922010016001910b0052423c01a86131c6a17ac86588771fe200148218087005a447423780dd005e43bc9949131006e029c1368030806f11bc2f18761108e1a34018c5c9225d00be8218ff1223a000c885846f04ce36b43af87df00621124893402d8006442c01a840b225e11cc136802f21de36b40168761222a211c98e881f226100be001910b26f2179c88091330622134401b402d8006442c01788ce800b21dc7f88003221638d42f590cb00ba184c2e5886121de44c4002911d2742102c88a912f005a00be21b9126800b099c001910b01d21a440028cce8053449c0268f5d005213c4270861300a200bc942404d805213c442b912709de0142014d16d1eba4404026911500522162026d16d1eba44043098421009a4a148578183034a1454535404da2da3d74017d101005338d471b823b0482432c8778047270a53b4154831d2431000e0148049009a3d74001932b21b9000e014802f2256449c0268f5d00c6445410380570c1613bc8578051045243bc65c80030cee10ac88087f106620842031c04d1eba4c34017912a809b00a4034912b0112432c8808e35009201348578c0b0085013601480692256449c04490cb2202063c0378e35028e069411790dd0d8a018c02680e3848243ba044c23b220100be880824704623d7412990dc805300bc7ae8029225601a61239100805f00bc86580292256014e11e9100805f449c014912b005e110c029402fa24e00bc029d13f222900be014912b0bfe17dc01790ef1c863fc401f908f04c21ffc03f904321ba016c0f29317215d00be014912b04864402014c02921de00bc88a930d1eba4e94670402f805243bc6099043211e014c88e93a91fe200bc034933724f23d7411b90ca80d34ea47f8808701b617a42348485225e02243ad884911ba19948984053805243bc2f4806901c600fc20f825321ba088486582a70caa1b8402940e3805243bc7ae84410456038c86e40fb84824402071cc1300523d74877904301c6423c71a9127031608dc4a590cb033e012c6054069982600a4877904301c603ec0348253807e4caa034d04321de038c0348f5c81f7410c877913105320adc4c8406b84464402034c4411381014e89787192265010e11790dc8053304c82185e9211e449c0148f5d261a00fc410911522620fdc029860500864ea49958ff121ba01fc017808703ca016c857805101f64dba021d043261a44542f488212262447421e92d70fd6212c0218ff101ba2702021d131091e21dc8978677008500a68938c13211e00a40c58069208617a403586b7275223746e18ff122624454222939680d7410c037911d01c2115c667804f00f21d549539289272a4374972913080d3423c893818b0052304c821804f00de01ac857806900ce445486e844504a603843f3928884a717a49d488dd1fe24e5c898406ba11e449c0c58029182601bc0a3819f224e0134865806b044a4372035d043009e01bc309806b04a6445402880e1088a1092026c00b224e410c09b8ff101b2013428a805112a1013609b8d830842184499a82532756013493f4c13982601640318f5d19c64372114c2292201304e71a8cb12196304c86e8cd51eba338e117910099c308ac86e4cd5854e4eac370870a996332c486e85cb21de08dc9b48f5c999f) (q (ReplayFast.packedGroup 6 0x1cec6dd88c688eb102c6d7939d0e7611d2205c9332a46162a1bec0530e5e149c39d89132a4623f20e3c1c70e760df42058493095e16244ef88b2895f124c2cb856507ea0fec1fc89df11fe23ec459857f26ce06ac47087c90dea1b5440184d9020e54c48f5440b9266149c489437d8816548c49a851b1265071e6d781c725f60df439d890911f631c423ac9010a4223da22ed26310e1102e480851b11fd014e02983318e5e0c72029c05312560cc4188c73b0639059617393508243131c0b28121265d04c64ef88fc81ab19ac040405391460354265805308ea0c72029c19d124e04c434c8daf0ac20c4443c85611232161434c809307ea0fec1fb83f9094a11dc3fa87f910161f2440387e10356134c0a386d10daa014c2d988ae8623161404983f507f60fdc1fc887d1236129423b87f510161f2427f81ab028e1172098c56107ea0fec1fc812b025212bc205813101260c742c283111236129423b87f50f9206aca1188ba86230c742c28310895f0c740958129020e15842c284af0a06162e39d88fe8a070fd41fd83f709aa200c40595390dce1cec39788b31a762422098c12b020e06742058503123e246c2c281310356508c45b440b833a21fca91840a8a070ebc094812b020e15840ce83f507f6140c49888e709aa1b5440388631a4636eca8c88d30c6a17ea281c56107f60fe42c284a52846140c0d585da8a071cbc2814561833a15942b7891e8a07548c46044fd89a64aa46dd44af83561cec25744cb81aa0c742c284cb1b5e13f4281873b10e9140e0d583f907f615943e388291b5e1cec2d184a911ed13f62658daf063a022c39d88b2811704ac0e381c50115132e491831d0b0a4d9c188c8e51c4a0c42257c8ff06222382045d2fb06ee02ac724815700460dd404581d889070f7406481d886a30b5c023431187ea0fec1fc856b0daa0c42098c3f507f60fe42b0848281ab223c451831d06a2035409884758e7623f222ec053117504c60a3814b026110ae415840d8a1a0662098c3f711720f4c0ec92e3081a04c4032910e881b1cbc499440b8e5e22021a8c31d0b0a1594712842a8683166c09142a9849e09b2091c3af07a6048a06ac31d0e5e0352029c3d300a64cca06ac2a9114606741fc856b068224e446085850e6e1cec49e8909075e0f4c620863311d62364a1b81f302261b5470480d4868322e42b583f507f60fdc69d86e7063a1cdc39d9539101a201426a810702260d046aa88fd07c2166c99686988683241c62088e8863b0674493427f828e4b8a0f1c209068106760ce892b081609fc0f1819d06a2103422e858d08ea053c47a83cf028e0c742b681a9279e0ddc2e9834e88eb0c742b681a9085511762c6831d0ada06a40f185d3107510360f1831d0a3a244ca3e87ed11c654d44764351833a078c1a889130b264a4c2d685a90aee021435784b686a30c7428e88b9033a24ac0f1831d07ee142c0a3856d07ea0fec41d86e70a06203440284d5022e51f4472419d83c60c741fa83fb04fe162c20681a90ada172c401819d06a214742db84cb09aa134c0a386e9020e045c368850b116212bc45743518b16099c40681e3063a22d428581470b6e0d4428f88ed280a22320cec27f0b160c74206856d0352099c3c185cb0eea078c0ce8e3d297623b4a2288e2833b10341e6827f0b160c742b681a904ce1e0c6a385cb10061fcc0da829907ea0fec1fb851d08ba16dc26584d500de051c0a786e7020e06742f1440d914610342bb85eb04fe162c0f1831d03ca11d445a851d09f911d60f1840d0aee4ccc08385eb04fe0c741fa83fb0356172c40184d50a3a243a206c5eb04fe162c0f1831d081a242c450851d0af2079427e440d8bd609fc2c581e3063a0fd41fd840d035611d43fa87f91016201c2ff857903ca4ccc45a81070a3a13522ffc1e3063a0fec1fb889f11321474496850a88eb0a640f183f507f211d423b86390c7e024c9eb88ad113619d444c440d8bd609fc2c5829903c60fd41fc85cb081a1fd423a84770c6a18fc04993d7115a226c1d685fb85ce4dec31945eb8ad60c7227ec1e3063a0fd41fd83f726660ebc08393cf09aa200c40585cb09fa06ac37488b08bc7078c18e88831112045c34188868ba71b9c26545cb87f60fe42c587c8863b0c7449193fb1255132e1fd83f709950c760f1831d0b9616540f293e91149172e13f831d0b960fec1fb85d3116a22ec44c8e41075e36bc45793cf110a22c4292814d078e236c3df84fe8ba7174c2f18daf1245178e18e88a28ba70f3413f831d0b960fec1fb888f1246228c487814b075e149427f8e41279e204c47288ef0f82236a13fc27f1249172e13f858b0b1e229c0f288bc863b09fc18e85830b164fa4497431d8b5a1274396892910f212cc18e89188b6f162c21545718786052406285b6863b15c418e440d87ea0fec1fc856f0ba5078e0f188fc84ff1644199829910f209fc2e5431d87ea0fec1fc81a9013e103213fc469063a228c1fa83f904fd172e2c885cb0b51174e31c93ec88570fec1fb842a8ba3164496f406b80d6008c20a84e68b9715dc48c41e38b9631b40f189188b971ce449445c98aee366a2dbcfef01e91576216842f0b76002c20e44d1883a1a720f1c1e3105e13420f1c90f10f2078c45145558c364a2a268c7311255132e13393b083c712840f1448f87c2) (ReplayFast.packedGroup 6 0x196c084406d896600c42bb85ab01a60eb4173864d04ce1afc36181750c1a19fc2168219010618c48f3806d10da0a2405980ad29de4eac17e802280972bac04a804a8133176c68f40959a3e33944ea877305b22f32025c00915d6102c4ea80950096034c33d869f16c6172c83080910f061dac367818d20ed02464228d208097275404a85770b264a4c41d80b5065a18546c3940325de18c4317804b128e1dd43bd91ff0ed2042404c404b81a602d44ea8093013a024424c8b6300962f7c5c18b9d09562eda025c0b507aa1c4c1d6828f0052020ca3b804b00da173c3c74099963a2dd45a882cf0bc502562bb89d50b2a1a242858c41284e01849f480d10cf61a7c09f800d211a01f411080731eb5002667f800908162bac04c820313aa3c5404f87750ef602548ff87a316c609445e684d305a6190a128c26904ce34849db8c92813333fc4ea8f15013e1dd43bd91ff0f4602541288b63054a099c04c821b185a172c4224267875a099a152c3f9194a30b41e28e4c84a327542c980b516c604262e58c1919260f24725409997060d0c5f040958b2a0f4c620863327d202f409f86051fa900260048aeb0816025467f89d51e2a027c3ba91ff013204245ba8d3712061dcc32b80bd17be18fc8058187203104264ea809f0c721dcc32b88a881333c543bd87fb0eea47fc04f85730b2602d468f86590a7a2d8c94b8c92812b102c4ea85950d12142c62093e90ee6182c04f809d178500264ea8aeb0816192c0048645013e16cc2db872d0c0e30aa004c05313aa164c94980b50cba1954686891d18222d6464582cf079203140a481cf0f061e1c3b587ab1c4e251c36782a3054a094404a80990212002232ac593016a27542b98f15013e1dd43bd91ff0ff62d8c32a853d1a3e196631c94cc8cab4ddc94b8bf08c972754575840b0b2a0f4c344850b18824fa4305809f0c8a02d43a5460b827e182c32b80bd1fda3f5408786a28c170eb49e7817710464af430546459a1a1cb4687460b80e23c0a303c3430e5a1e0c2128d0c8c0b043c0888c5e8bff15ac36a951884370b141278a4c83db0f740d7864d07620954171864b04363a5c30380b3010e4dd40f645fb878a052408895548bd7020c7aa42d99c4e027416c877b0ed2178e03994f88ba747bc4a3458b93aa162c65f83af0ba605c40698b630b964f3c0ba9349203d174e20594690ba5176e3968d208ba720bc4ea85b301a619ec34f903f0b97031460c45b79a6e343c2538d37185a343c167856f0c72167a077c845279a03ba2d9cb770e5a2dd22b8d3af0e82453a255c2cf00e612ac2b8459f818a03cc3b2876723fe1fdc9fe93768b17102c0f28cbe8ac315cc6e6440b881634722a0c7311a4114c639c8d1e815f0f0c057401d96b60ecc17d942d02d200740c18505819248fa205c40b095d132e1f0859b20ae4b8ca3094ab1d25131e17a94128817347420584c7099635541fb4503894a33fa27fce271e2a2f0a263c40b0996508c53584c70e6e166c29886e71cce30ac6518c4109fe31a43ba82f506b61edca0944c793aa131c2548ce4898f27541e98e670cbe02fc263856515d614141d685028a0b1594a17850398ae324c29a8bcc898f13148fc86af0a0a140c2638b828a07140c6494505954e2b04281c3612a7d13fe634837b15f9134e0f98c5689971cbc69044c78cb2389a262c2e723f1102e68e840b095f1cec65f447b8e5e1cec669440b9a3a102c1fb847785ca0212205c40b07ed11d6397845c881729ac20582ab13aa11d45b18bcd18320ebc40c82bf124203141e4824f0f0e1da43d582a50cba4a442a19247012643b223ac2ab13aa2d8c5e68c1912421e0c3b594a115d5102e53589d508ea11dc20582bf05ce1cbc6168be11242031461280710f0e343c3b48e1b249d102e4ea847508ee1cbc2054477810a0b9c23a847713ea289453d8a1529c6389a23bc08505ce11d415f872f185a2bfc5f080c500e2539223ac72f16ed117639b8d3688170ebc4ea845d144a29ec06283d507d2034c52194870815117660c83af07d205d41f489d5018a034c649814905924082205c2c91cc50fee06283c900e20b246a543f986864edc5f843f78e6e347a1fac73716e90df6a32927d00ce4cc21a0d4ff0e350cc6a8e9296863b189c35c402f83fa4eec017431185c24ada133c2e707d107862628056826317cc20c405380a60cc44954053863a1cdc188831d00a616142c4837d1166277c45e405386820c440f0813100a606a418e856707f20fec2a0878b124a38f445c41e186fa014c0d4831d0ace099c4068d3b0dce0fec1fb81e0868323bc49482a98dee4a0c1ed87fd0cd6199c1a082a900ad0d06313870e85530c0c942950084ff13cc80e86e10bee1c2c06e88510cce2ec46d441e184fe14120e3c0c5055106760ae80b080f3166403c81e080a706744938053114502c605580b10045014e029872f038e0d041fa840b0a52148c49989df125d102e44b889113be146c44943f586820fd439d888a87eb14a42c543418aca1cec2cf8341111614b447b4341875e4f3c44783fb07f214b429183410816277c45e83f511e1102e1fd83f9118223d41fac1ab21424a5a1a0c34112250df61f082bb1249071e1be80530e5e071c23a86d1081615941fa83f924c636bc97d8093095e21943fd847b08ee18fc252845c895f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x487428746d3818a2fea365c5130a1e057c90d46c58c4a1aac77346bda7560a2a351c6e50e0d11c635186bd087211c235ed11108a63d42351d103220e111c7a741b18362237a34fc3571191120624080ad0045031e0638963129e043c4d14691a75650ac147468d93b2128c4e5467f86c60d744cc429d853a435233cc0c5182d19de2c48b568c83200493586408ccb15149c646478c9e191c02b44818902008a32dc4ad1a21196637f87908cab0004797464b8a5a14a4678464588262602240c4811c8d18c625484a519b505860b0938e82ab057c0aa462f894a3412143c25505c60a1a311c4a51969182e260857b152d181e3978b4a8c0b19bc826415582aa008a2f1c72f1411176e39785cf8e6e2df22e5c481072516e6397873713cd167e3978737150115a639d872f137915060328022802f005c00581408a630374335861e89c724840628b0288cf00ec56e4353810e1afa16cc0dd2aa10ab6376810c82071b2c0818402854b01c41b38196837f31f406e40998132519c01a4099806a275416d8cbe81230f7412a83b5063e001424180c902ae385c903400582a2046c002404b874206ea01ac035009611dc16c80350096026404882a508ce15dc1e881b5001216b404283ed0b5251541bb83790a9a153c24793bb06a6550c2459139034a069c07e81bf02f61b7436b80890b8a4e7c31482ad1ebd0d4e36883a90ae600241a984e309ce126408386350d7a1c6a271c41509c64c1a1a9d48d09320d4c99384df807e069a247c70b0d2a1c42233c0350ee6012a230c0b925750a9601a804b013206d44ea8773017a119c32b82a51fd90b66025803508ee02442d6946d1b35012e048804b18da012c01a809105b215dc4ea85ad010a509c26f80d30b161a7c81f42d981221724025c099036a0244004803513aa16b4042804b05ce1abc35b80bd08ce4a4c388870f24da0b64069858b1f8d0b662ca940518821c0c2dd884e809700d404885ad093a02644ea909f05b21184396804a88c330ac5ba86071a6d012e2b98c2d1a1e2ddc31c804a85b3427c04281b513aa0f542c9929328fa0fb49f488c5075a02f4233865708c23f1c7f680c505b230aa230cb5916d62ca42b48b0e813300d404c83d1287e2baa04cc091006a02642bb85ad284e12cc2308aff0e5a2bf2230c4b3075e47dc31640998122002401a89d5091e11845758085075e4f5c9fa93cf0236026417384d3920a2f04a3c44618b2a07941e98aa715c60fb49f49455075a2bcc55984d3153900d6048803508c2150465f446184d21182257c26928dd00d60488461197e12bc2a0803513aa16ac2c58cff013e174c2508ce4806b27541f08035001a4cfc06085ab017e0e3407185ad0836189c24e86af21c2174c87390e9013e113c66f44af997e1504048848f905e2baa230c531197d03460688cd10e5a334a1fcc4a70b3d02461fc83e3012104be09781a087f312bc68e43378826024c627431f876a543a182c0b1249d0bf62308304854b0b6468f4091812232fc23b83f8821304241524091891e0bf465f89d5063e007c6148c67074616e45b980c501222f7412785cb15f6389c3ba91ff066e4ddc1a18ca10b0602d469a45cb803e319c1d79523279e34d465082f50c4502461d6864d05ce47dc1f5881915f60e0469a828d01220d0a2dcc01f18ce0e8c33a942317ba2bec1278e2707eb0274021431f801227541fa872f0b720c7c60c8b63179a13fc490431f863e2a9ca918c2c863f16e457583af2a4650fc9e7936716ee2f8465283b918d606ac49083a7049e0c7a2dcc3ad0c9a0b9c40c83eb19ea30b45bb83810952256c14644ab8b122d8a23ac2190b8e16ec372893687eb0f4c33a90db18820ddc520872f1a42166c99f94871d2600340fe826106310bf665f909f07ea0bf423a872d1a650fd64ea83d52a46348c255925707e916de10482a314fa1974373861e8b17172c5b143f587ea1cdc2c48c2b17be140e9bb84ffa5da5282255c73715f9123e00483f9197e275424784ab0b16140c6148d0b15f62f7427f934d0435140e2338b630b96140c3a785d3154d162e4ea83ad05ce20642c58c291a162bec5b98d350b67538c78a458b8b161cbc687458b894a1cbc5bb8aff185a027c06285d2895736bc1d79523287e02141bf82e725ee12ac6148d0b18ce2f7469484d38daa3ad2255c72f16ee30b46878c2517c1123e4ea83d30cea310486d942306ee02f452084671fc6123c63383591941123e233872f1a42166c07180290c4e3f7c1188fea88cf119c050809f1539119e5e1809d15c50fe61fc8d1e88c3171c2e6845d8cf21caa1fcc9d506d71cdc69143418252068217ec45d1a690b6631c863b178502563b2876708ce1dac1b58872801329ac004840b012a1cc4690873904d2347a085c0831ebd034639887391a6d02562058009012a0342029c05302150a96029881c84a3014c2dc410980a61d1a04ac0950e6209446904095873a1cc460c8d2113aa1fb4166809516c604248ff87cf07ce0d7c64942518fda123a068c531001102561df83bd163900260048a6a8097027c2cf40098b1632fc0258477001101b63618635014e0d02004c40b15d60024036804a812311843c1406d806227542b9806d16c6172c04a80910f061dac6e68e271b1e1b3c5c88bd5020e1b846ba854d261d02562c980b5179a) (ReplayFast.packedGroup 6 0x4d445788d9f0ef61da470789da8fef048c05986050ee10e6641283990bb71cbc538427385a609ca1ccc12329160e6430383990bb6048c1cc80b304061cd43fb84a50e5e21ec59747f78e5e25e239ac72f16290e66091948b0b3a21fc1f8887f10ee22140918735094a383c3b487d50fee0efc1b483988d8f1cec36347358e6a10aa442c0b311071cbc39d8bae90ff21c443b84a501660e2c43f8e0f0b121d948ff929711031cdc64b487f81660e2c25286fb1c1e1d9c42f870b0da236ea1c5c59d0e5e0e2a43ed2ed292d21ee31f81c290ef21dc2b440c7818e04fc7ea48778b7221c623b812290db1cbc31748638e5e26ca41ec72f13152096a45812290030f5c95847f78c0a3312303c73b0c0d1b1e3978ad28d174a5c64b45cf9b9a367c5cb453f993231740a483c5104914ee2518b6685db0bd429f82ec84a71cbc4b441238fee277c3978123183d070e05082d31c1e516413941238aca1fdc4ef872f1a0a02cc39787f70b3a048c40085b904a6173c2cc81c30715145e127863f10790e2e1b58be684a7309439b8be6824702cc39787f70a2e18bc09185e31432255c2cc81c390c6094a091c7f70e5e145c31786c70246070c397862f0fee094c060838b16d1070e05987f712d2070c4bc41238166262c58a8aa10b32048c620868b17b62e5c08986d50a760662363c7f70e5e145c31786c7016606d434689470ef61e8c436821b074a093c0d48979136618fc1e983c3050221c415f91f9134d21b605987718e5e2f4a363c0b30ee2178c50c86c712ad1dc605994a312f22c5410d94591c1d1b1e65382528a2f02cc3978517143230944ab45178e5e02cc31787f70b1221dc43c83c90a2e1dc494b81490f061f64294886d0d8e2784612868a90db02cc5e983c903563094a9589a68ee326cc6128ba08a2f1bec1e780b30b1221dc43c85170c960f242c481ab026a1f642d1898b028e20a412783a7298a0d3a28bc3af07d21bec05984c11b2615f43b8870f10da020c35b851690f32a84612896890ef06d434689470eea47fc9bb89da90eb128c57748738e6e3452140cd9f01460a02438c3a70c7e367c05187750ef63e0c3e187a327e11df64ef8b6886530ea4aaa8947020e024c19494c305191d660d4877d292d127e24f875890db36a49ed84e690d707cc13741c3875e0f4c2cc812329fa35a49118c4103ba4afc0e1486781422a0a14ed039053a448a325c64b14c2149c53b421f843e143a400c4a51001218e06094fc90c32c4c6cf8a909097027c0508a9a8d1b21ac4b480a31315196e3f389da89130e8424446558cb61a32190c3210ca914c62e28530878f0f1c42543f18e920fc21b5c68106d5213e059809883df0f5c0f7484b829a236a3edc5750fb520f61d2883c83670ec40d948398ace168a074c1ad01d11fde39d87f68c5f18bc4ed4825821e55523fbc7f71047188c4da47f78e761fdc21548218e5e32ca40ec72f19991fde2b287f714962d0c15d83b9253231d40a487d90a5217c465e481b8b122d0a409d54b15751fde39d85d9085514f651f8357146111e62b187670ed21fdc41684790a7a168a408c9cb0c7e260a232c1e70dbe015a12fc46504bd12ee39789da816712eca0880b28d9b519436647f98ff234e23b6c76d0a29200ea74934a8feb165c94c8028897712ec05989df0b711dc642c934b26121bec033945e8d9b1e6c86c87f48b971b342e5453b8ee21434402882b0a76168a144d2791b2e0a22400c9e7094627423fdc219283e184c35d43898a1a20ac2d140a985c20e2410980a88037435400d90e68ff3434c86645e58bca539a3fac79b275a01e203ec4c10fe2144403e47f1807e00ec273451180b6017ca0a421f843e144225dc0b30ee612ea3f7cf390e323cda25dc0b3097602123f3cb69018a307a3b0c7ef0a2512ee05982e70b3a12ec05982e70fe2034c3b045178a2e430a3b0c7610fce015228bc5171f0e08948b345178476145a3f9d22d0fe608c4a5a47f3a18e088c86b47f181660f4c92b47efa746143a3f5c209102105e60bc8f331e9a06347aa47e7895a0a123f0c5c70c511f7e12a94b900fe00f4a4947cb8dba24423e4c0b910491f1e51080c514091f063978cf08f7f1cbc59141358b1204d449043fda4da0ff23c8c72f181908b6789822d1e0d1e3e3978c268f1b1cbc524478b8e5e28a23b1c72f14c11d861c590370e6e0a123afd09b1f5e05fc85c41418a8a1994a03850e819b39ec06681408d931b24a6f475d842605bc37540b381661d5639d89b48e5748f4a8c448985ea043ca8b44818e5e32ea059c0b308ff1cec215c72f198906c608985290856168a059c73b0eaa165ca3085d90576020436980d30e560154326838106ea165c38986af0d56230c146903b01661224243847f206606c421c8453090240d402f8f168e571d5439d859d0c46165ca3085d9096a1caa3adc45b089e3e4a3acc52d0fb11d563aa87578e761cdc4dd47558eaa1d2639d87488eab167439d872909761764a45872a8e931cbc39b8cd88e8f21cc63947459e2a2b22395c0d30da640da394c4ad19851b4e3698b428e47189402b471b8762487a0b0c2fb0df60f5c0b0939b065226fc94e46ff8dbe189c38846e3929a01dc4e046db84121b6a12cc259204d1b6e4d5849f1359191637186448daf1304a5645f18982165c37a85f11072)) (q (ReplayFast.packedGroup 6 0xada004ca6d094a0024533872d14d21fb451e882f13e2164ca3e93e9145e29941ac88c880131294004865714de18e439682cb0af20ebc0f2882f14124fbc9e78a7b02ea127c52442cb817a3fb404ac0950142027c4f44095927e028c4a1400994c629bc2b786390e5a00249eb81e5105e024c3b983f914110026004877305be2824514895713f61a2416784a7013e03042e940098c7215bc3b9800907f2255c04f89fa80134a4c1ea865d05960d1404a82cf018a1fb44ef89ed00121fac71e434593d63c543f689df0eea28742eb8a24859720ec37392930cba07344a283c90fda277c280894925461e1c3c282cb04121eac3dd834505410fe65148957059e0fe2280c7ed13be252471e89d48973024c9eb4095818a0b3c04f809511ad1296525873914dd127e0a790aa89031bd434340a98722120405481230972140424f9423094a25548ff88270b12026432a85230aca168a25cc0a9093e511c24044a58e6e2d721c8c0a90722127a251c62700ad0e4605483250902508c0918099094651f42b28c53072219dc6448b5706b60bd429183c51c7a0cc43ec87850dce1eec3fe833b0c621b6c4c744a3869a0c92240c0a90902127e39d8cb48923208c2d1419582960652240c481064a1244054859d0246102c2918e670aca12946444491864a51f424f859d0246102c29180a909220e442b284b909462b8225cc0a918a5127e054859d0246102c24883910a46159424f449181520c942ce81230816148c2c2950b069a195425c86570922156c88d8a990c762b9a280c737191d12960a68ae118a6128e1ad8194893f30dc55e83670329124639b8c54832b06546e643718aae4a141b84481a8fa0c921c8c14d02962cd2192c0a90e5e341213bc72f15d102a639d80a882cb0d941cb83e681531cdc0b280a91985083e39b8ad0815302a4a118737072202a40b2812304ee347c29183251cce31049718c5b10ea325c0a3820e864b148c2c28c41064909de0b286550b3a048c054840b0a4616141c88d3b0dce05942b185a3104e20ac3db850d1cce325c0a6834f12ce156c1b089a503c60c444ca40a98e6e05941c8827719861cdc5b38737024602a432b80990296511c0ba8bd10c7e42aa054c5630246167420586550296148c2c487130b461f6441383c9078a47fc64b8dd9018202a4204c285132909de1c8816504ee0fde39b8cc287b71cdc5a4427787b6048c1fb85230b0a158c13b84090ed620a429d85a288131cdc430427787ee1204a3e827686df4a0c204928f092109de251814b0a46158c43a849f17a2316c1d2877b2aa61e8c1b7827689031cdca3e85230b0a0c9619285630b4620a43b5855b1b3e2e521edc12307ee148c2c285632a1651f41ed84810ed620a42d184a315222cb44128b3a89031cdc24043db8a46158c0a583db0b0a128c34587830ed6127e251856310ea373462d43db8fb20f14440439182ca070a189c80d0a010656087819483871cdc3978d2682cb05942658123072202642918165062619bc3fe9283065a070c854431382460e4418980988723059409180990a460e441a6838982ea42a21a6c3d50dee4a0c9e783890ffa19ac1bb928506990e460a3814d02962cdc1c4c3d50dee47ec9e743139686052c2b18bfb0792127c65641c3829a052c59841b385f60f6c37b87fd036506c61608c2e82cb070c18981650856048c1d78c41279e02641c4872f036212944d3898b121a27820d8c5230b0a158c2d18829105a20143b481b107220ca470789a6872331941c889e083632e5c0d8898a8b0f07cc23cc20921750e261d783d30afa273c7608a7903b10c4e0b281c30856048c04c83af0b0e1cbc317943b0a46158c2d18827105a47fc3b483131c1e25e4a97899686272c544c58b89018a37620e1c1650856048c04c85850a461cbc34681c304060c4c4a38253154218fc25284788627158c3bd876b0f4620a42d184a51316265c1d3863f2911070e189825315422ae431f84a503850c4e2b185cf0ed620a431785a284ef028c31f8f8304ee043c189885a86531b54a8f416582460ca4215856302ca099c1e98099098a1614291872f0fee094c56284a507120d3a3fbc5230fee129443189a7104b053410747f78a4616142b185a30ab620a41d48e4f134d14fe3c4886f2a4d0ca6091859d0e5e0ca4205842b076a50ec09182670b0e21b429185630b46209c8ff882516d10ca6397858706521fda107c35b041d0ca639783290856099c1018b690a7e2bc2194c72f0856158c1d682e704ce2da45788c1f0a7e052c41283c9098a1e0c1bf83810ed6217c1944825a52e3dac6a347f78ac6334c5bb8267194a0f140a4849f19e91d762cd83e126364cfa151c0c105450c9639b8aee84f709ec19240af829a02ba240ca911b9a2cb21c8c4a50ac6383c0d8c1b117b50d3e0a687f683671c3c1a7834d0c4a4a120b3c0e1072206ca091c73b02460e2c412948b090104ce37d83d7035a0ecc0f782fb03ce4e3c3ae8ea900ae059c09b8caf0266008c193832184b60c82412c8710716277c39788728fef01c41b0819687331cbc534438b87161954091838b0c0a21b21c5c59d07321fdc1c585b98bb20fc223cc4791c1d0e2e4ef87f70b3a12e405986570b720e2c31f911a8fef1fdc09186050bb51fde3fb81230c0a11fa3fbc39902461fdc397860505ca) (ReplayFast.packedGroup 6 0x4a948b1477d8af6105409c925509da05dc7e547038dbe043405f466b888247520e3cf890a46071a00ec2fb07ba06bc1d9801d0c973aa409b42ff8df2416c1c382ff1dd20ae203dc07b21a63ae22cfc9bf1dc9071e28d852114b104861ee812116b6032491f807881af07c417e81e301ae0eac3258703279e167c2f1878d0cd61e1c3d5808505ce1cbc4ab81c714311c0ea3e80d68df316fc2dd87028d5b1f1c4a6466b9c7a24844a4464b81ae0eac9e781e301ae07c4325814b28fa13c40ba80d3203e1cbc32d464ba8fa216a305c72f167917861ea91f920a2187c333866b0d5a3bac02b45278bc23d0206bc73b14961fac0f882fd03c61cec5a185230792052c2b287d9093a13c43978cc5036605d406b45178cba14fa281cd470f06201437c846f8dce5244368870a88571cec39b8a5287172c1c5a28653150d07c604c81d5885607540f182fd03e202cc4ef846f071620f4059858926ee1e0c3b5872f0d1a251c43c438b83e2277c61284ba83e311a41c580b313be07c43978a9312f22c54162851688df02cc23481f107150756237877d08560bf40f180b313be07540f8845d8e5e094e574858913a2140c5e441d58e5e196c25d93670166182c1298589079207543c1876b23fe209c2b294a108ba149c5de42538b12094c9bb91ff104e1cbc2b28af90a4e2b7a237c77d0856218417e81230166192c370846f0dfe2354aac464b93be12ec32585651029192e397864a902b20543978cea90c70b14963486193be070a359c6250d5a1acc9cf805690b71cbc5b446618cc22da23bec42b03c61cbc3be46618cc22d9a41bd259043d10ae04c87eb0e761194215482d849e0b04a244815895204d23fbc73b16851fae39b873b19851eb639d83da8edf0a144ec411d82be047217ecbe905fa1cca293c5270952168a0f8c3ab025250fc34c837f03e10bf6a3e82fc8eb70f140a787d888cb035446680810cce1192399c72f183d1aa6369898c8b83203ca5041e38eb631040f18be885fb1cec5fd41e38d52078c2e0873b0e661dbc61f83ad264a4b8c0a883e10b36415c99f8713035e1d746b483930b960bf2399c5c118ba17043b7873318b51dbe35485c10e76504461f46a98b8226842e086a90b3a0dac62d46a983c61704354933f1ad24c9499f80bf26ca038c313840b83fa1fca1a7c09f013a2e320f1c5c11342102c2e0873b0d5216740f18a2b05560dac51a41e39a76166c3d6884f0a461b9c2ce80b505560dac61d8361029a0d3c3b781e28f5b167426587ea8eb7170439d8c3e881717044d085c11462170439d86a90eb60f8415d859d0f5a102c3f487f706d62e523fbc5670a461614a50876b105212b42d147eb86d631123f4c737156d1eb626586a88eb7508c61f474b98b61ccc62e44ad895a316a36dc72f146d1aa62e0868b8e5e317230ec9a10952311a2e0c61d0b821cec1fb861d0dfe038a33bc51b1979187639d8c410855095e12b8e468b9b12b460e4493895a2bba236c039258911765ed8e2715f1022e9718151267e124c2cd8713035e15fc045846d011e157c20185bf0b8e173437680e308b90c2e370830b281e1c2c38882ff0c4a1c0a2fed3672712516a237c6e11d350fc61df861c84cb06ac1e28e3d0f061dac3a18265128d091673383f0845b15cc237406b8af601aa115c22d045609148004271906e09c2186c14f1e12075a151c2f5041238f40a78f0885430e8c42f830c84971ef43d582a3267d083610682a10bfa092a113c2271ece4574119913a88971a1c225410586ee0412007c00f001605ea123c6a9017d089e1238227047e3dca123d17f044a3efa117c677045e08c41238f70845f45f41178fba8d0f1a1c3ad83448d0f112422a84571f2d19de8db8f8d046645aa331d08920f2061479946579f6245a42218fa08897112c7d746558092107231ccfb723c208cc8bc463183e62c42317c815255a1b922f6cb1103e62caa033c0670349175ea0487cc8b670b2c938401986ee0062180c301023e506a24bcc31041232a2231c3592471008e24a8497082a118c01145578f5a4b1a280c58d1a39129e28f866287b30f64520439b87361402084c20b041a04221f9c2fb07e504b6373814729b9047608e812d0045127e94186f701f61c2a1fcc10d29010a061d486d5297648cc2f640c7829e28fa04ac59525c60f843f685d90e9500a633787fd0de63b9a004c009005250440148a6d001211dc53184a7017a02542eb849f0502031c4f589ff0c7e16546208f8327d2286c36a8a22850327a44fe859518824fa409f83f8818f031c0418f030c7e0a0403a89ee818f25042ca8c4127d2031a24fca210b1e127c4f485b31285127e24f893f0c7e0a02253c1e50bae28444a68a05094e2882140c3a5049e0a042ab449f893e4dda2abc24f127e0e942ab45d78bae185e4178a708baf02544f989470ef61e8c5108a1104362532140c2c50501155e1608280805329b40048557005114fe29f8e3c8b9f0ef416392b4805300a452544b18daa12c2014ca6d00121cc40148a05099629c2014ca21039a253406280d30106295c53880750b261fb40148a3f04123c6a2abc55714950b7e16f842c8ac70bd447c45578e6209a4538453b8e6229c2280d4bb06c64c4a253c343093f417410d43f99416527c5094345a38a476c2288fb085bf1fa4165c61724d6))) (q (q (ReplayFast.packedGroup 6 0x437c84142d9907e058416c4219a4c60864a3a85c70b761a8a281c72f17410c6e1cf81f306ce0c6a201c5030e7a100a279c2f5049e07cc1ac87c488570e8c276419586ce065200ec42b003a100a1fcc3df09e640748288c210bee0fe2281c73b1889140639b8b2c89ff148c41244ed858213b2017c02f217d135636a84d489fb2aac55b8c9709922a42276c1f3049e0f0c17a835928a61c643e244d58a362452264c359054511be39d846e841f1cec10744c38e5e2a4a258c72f158912ae3c685e30db60d642b182a31451128e3978a18893701a424d42a387920a8a24dc6bf0d86199c25142458e5e0912246c72f13f5120e25f84b088f70de4773410d8b0a04342d141ef904e20a48ff876b1c7a07ba180c39f060111be39b8bac88bf1b5427e44038e6e31121ffc7371995071e0e392fa848b091455043f387fa1f8437243eb8cee32fa1d9c6f50d960202186c2f506b20c32082c2f502090c361e2830c804715ec0114391877e0f9a1c5d22b005d0e261e1882c870715b490b43298ad60ca212ec3bf04b9075627881d486a7162428043418b7614c212bc2fd17d500760be801c81af0c1c06b41f1860e07c2056c0ad04ad0c960be83248283150c0a04327a7b21c42190c73718c50c5e0f982af0c862cd2180c6d50c7e07cc39542ff85ea325a158d37127b2526a157c39f03e60d6418b428f8cc22c6a12ec3cd0792300a12dc2fd29762ff20a9c153060109160f98ab883f319bca30854d0a860b6431394af0d7507be4098c7283a7074c69d41d9955e2674a508b8a83a731f407141c982b252da0e3c12b0afa4b4c27386dd2641055e34689d0823f120c08f81a0820b0d64390408b8116071408281510a0a055a082c3dd0906077408d80050a9a04120d9c2f507861d620bbc80f0095059e0f981b082c30e3c264413989e2049209bc4ff26c104ce09483b3035a0bec1eb864b28590496094869926ce241405d83f302f60d02086c82723fe38f463a40e1974e146c5d440cb8e6e2bda05bc86715162c2a053d45b26ce02ec482817a80f71b643814077803a029c18380d70ee610ac46885da803b029c18380d7016e007407081670aa60b8c05a8748803b029c00e80b302ea02dc00e80a7109e0c1c06b80cb11a2181c03d8083029601dc79d40cb814e02dc00e884f0eae1eb40a5807101063cea05bc0a7060e1dcc06b40a78e76029c0928391060e035c1018a4a814f049418380d70b3a029c10180b70bb60f7c302905128c21ff42a686f300d2097406e8645021902de092830701ae029c2ed83df20a21ff4379806904ba037436f91250e324482053c125060e035c05385290a5a080c0658e41016e01ea065c2030b3a032c3378081021b1cec34740cb8e762072053c125021a1cec18380d7003a080c720849b020e04e430381330b1206ac40e847b0aca12fc28183cd078a032c63f880d0e9a213409b88051056117c38584d50b46029c20283fe826713c4099873b0b12080c0bb83c502920d840e941398afe0ecc1ef866f03660204a3087fd20a205d4379806904ba037431386b9081e020c0e490a91eaa447c2438a4726710436092830701ae058408680b78dc215ec1ef866f28c21ff41c190510a9a153c379806904ba0374313841309da12642fc8139064202da086c125060e043406b4183895203220b0c73b060e035c092818302c2007410181c7029607640d9838883b3052c2b285890d8e220c40e81110ca61dd43bc880b100e11bc91041c78b120c1c06b8203198e2b3423d85fb036631e20b0c2030c0a220c39d82030c0a1b1c0f384f10aca162440e86530eea1dac8ff882912aa168c24e817703de04dc37d806902c21c241bc86270d660d4a0bbc72f02ed060e00e8125060e035c10186070aca0f7c337904d28c21ff482881210a9a150c379806904ba0b6431386df0d72127420780830b4620a43b58183082613b42388107167e47a454441838e760e2a0bbcc7f0c0a31e2065c3b3035a31fc6668133026e0f5c0658cd304b6052c0c18d4304261b9c40b4169952625e4a4b8b1482c738f464b4125860e035c96487ea82431614255401d860e035c00e81211aaa07b419285da8243007418380d7024a0f7418887490e264dd40d7825507623a5c38180e1016604843be8210824b0c1c06b801d062202a6054842a82430f740d7825507623a5c18887490e26166c05f85c31a764dd432781f90056100caa0848d051d01ee39d8820803b0c1c06b807b060e035c00e8d55021b080c23f40c98b8220e200ec30701ae007467c81c2803b00742bd86e1060e035c1ee859d23f21d2412280bf20a204343be8413267e0324261812481970bec4008001064d007618380d7003a048423f84cb19f20c1c06b80cb07ba1d2405f86710ce634ec82882b100ae00ac3fc4121860e035c00e83dd04060eac1f582af017e070a03dcc4100f5007600e830701ae31041788d5508fd007618380d707ba47e400e807b81521cbc2158d550e76295200ec30701ae0f7403d83b3003a048404c81631aaa05a417f870a82d31b7c36c808705720e3c3128083038d058e1ee91f9267e1d2203dc30701ae0f748fc933f03b2481c3a485690b3202640bb82fb02d2058c09b807b0b3e458c7a983791ce619a435581c6826f07bc36f86d9026e0e3c0348087273d05de0bb8e87016e) (ReplayFast.packedGroup 6 0xc1c2b381770a9605a413384aa82ef02cc0d985e282d3159c05981370a96128a025c0b302ee0264427873329d20404059804b098612c40d583c912420bd43c181218e5e546c550404ba9d20404025872f0742159c0d480b302421dd48ff8921162a182c12793f28243525ca5d8bda80971cbc1d08567035253a4059804b162a05a4090860a809713042bd83a10ace06a4a74810101660f2449087830f121daca4b804b281a140c049810705ea139c1b98415049a034c7238155034105de059818302ee07be3978aac82ef060c0f78567020202cc1d682e70c6619341c08791051a06fc049817683df02cc0c181dd82021cbc2b38b8929421dac41481bf0f21060e08080b30306130c9b091ff104e1cbc2b281bf15bd060e08080b30ace060c1d682e70c6619341c0828d0126012c3ba876b23fe20a449081d1a88606fe2c284a90a42168a0c1c72f020202cc0c180b317a5060e2c2813716aa14840c14101816612ea065c347020100160d783b520ae0c7c00285ca8167032c05987ea8367148c1bd810f081a1de2064c51b0191032e06580b30bb9032ea9180ca82c7248406283c90aad03ee1e2814f0a721f62079c0f3279a0742065c0cb0b3a0eb440c82e1109e07bc059830701f6058c1b584fc82c707bc2ce836b07aa0b84a4381ef0166058c5908b3b06b208240698285209d058e17081ef13be02cc42780d3050a058c2e684c9192d058e15f8585060e058c5fa8359061a053ca6c82250466408c823905f001e53b20b1c567026a14842648c8481f71bdc94180b3060e03ec317870a81f71bdc94193050e16183436e8628819707bc2ce836b13be02640f780b3036608645b3856501f6096c0b184930196077464b40fb81f607d464b40fb8ce203ec0df870a83eb187c37381f482c7389c3ba91ff02c5086624f821884b72f6426a8a9e84332bbc26a8d188367277c04c81ef016615941d1821904b62cec5488b1303662c8212dc3a30aca0a1412d8aab170e17345fa885305ea099212dcbd112421e0c1e481ab05fe546a10cd283260a1834175837083df1cdc05989d883c3148c2c2855a8243093ca8240b38166048433a81211aaa399c32f80e30c4e166c05983d5060e3a4c006840a8243086405983d502420b9440c802986f200a2090c0b307aa0784319812113be07bc12d809883df25c44b6896b12b20e8c0f7425b932213244d74121824208661a680b2824302cc1a083d5024219bc172847b1031048610c80b30556277c04c81e102422e045f78aa50aca21f471e412193be04849bb8783079206ac155825b026e546c17a8abe84b713245cd41b3849e06ca10cc1e10aca02cc1558219150a2c1458b9497013a1dec3bc87a30f660abc125c71904e508661d18a8d161a2cdc0f7c1a909d90786a9180b283bb146c3ad410daa6e2d0c1f5810c816702cc265873b136a1cec059881b03ba1ff4a1a86e7149631d41988b4283bb1cec05980d303ba4a6404c86d31496148c81c41dd81a61cec05986d3149631d41ad903083930b8c91d41bb872e0d8c16d83e6835b101c22f41518dea1c3a059c1510166181437a87f501020ba418381ac8103020433380d50b2e189c0f083b2835b1c1c9dd90cc82a30aa40a881dd0e7606b42b283a3013231d405f865d1a761b9c07186491aaa16140dd81c90a360864151820903820b2412541c9817e197469d86e701c616ec2df8d550b4612745fd849b0412070415f824a837716f42dd882710521edc3b581c11546096c0dd940d02d60cda0d6c099039206b20eec1510132022c39d81dd03931ff437381c9168507760a8808b0e7606b604c8c7517f613245a141518552054404c8585035a355469d86e703ba146c39d8219054607bc63a42a383a626da10cc1d317f907be0e087b90ed61d1465a41dd8aca0e8c39d88230b46209c41487b70ed64c8c0e08abb0e8e14a20e0c359098d06b60d681c10ffa1b9c3fb873b039307d463a41c18b42070439d81c905462fb20e4c4c918e90706a9e873b150e2d044b9809f0da6174a0d6c5650b0a06b446881c10e7607bc24841c18e762a1c4b98b07104603220d6c1ad0e76208c08641ad8b0a54f410c81c10b4620c43eb8b43072e0d8c26b4151835a0264389830702a20c046aa80e30b360f8432f81dd0b7e189c3ae8e93039200341c983b505d207f486643018a36168418088d10ffa5184373854d0a8614b417a831706b22f8a18bc59d25f20d6439d8b41168a2c1c095838b09ce18fc0f9913d2282376c86143018a36168418085050a521cec6398bed18ee0b243a7812b0afa024c61281cb076a2e62180c7f70e760a8e1ac82a317f5054604c81511aaa23443fe94610dce15340e0852d05ea0d645f192f905ea16145f185650b46209c414883123fe1e7c3d887d706020a749698b0712e61b4418b452d8e7631d2180c56505ea38f414e8b41160e0c045a2429d872e42c20a8c15103831cec411415182a202642c281c1053a14b428285290aca04d2296c4c92a7a439a294c73b1351141639d8b308383054404c858503820a762b285a3104e47fc10c8e3d17dd086639d8b188383034c0e08307222e1abc93b821905390706174897b21cd05460d68713060e038c2cd8d3b07c207742df875d1d264cb499f81510392003404792fb28ae0e4c2af83b503820ba44bd81fd217a)) (q (ReplayFast.packedGroup 6 0x51842a787fd0dda19bc18e82d880ef01543fe86e7286a00a4055807708ca026413f80c90e760faa064c02901f614b202ac0430052015406480d78e76188a064c0ab00ee09fc02a802908ca0264154873b039a043202ac043005e0bf406281cd019212740698054819302ac06482590dfe0374385870f0db21c8a064c02f05fa1cec02189210f0e1eac0628029015601dc232809904fe159409a851b01c20aa41c48c7681571cec014802f187d010e3aa80298052070ca3e8043005200bc3a585012082078a021c029005e1d2c06483ad0c3200a4017874b019202ac17e82c9018a277c04c89210f0e1eac3c287bb0086542c01780d6819300a40648029015600bc3a589df0132548c3f4813729420bf43ba91ff095a38f40258321093e035e39b8c3a819300bc39b8b94815700bc39b89a48053504401781770406078c06b81d5015600a40928735030600a401781770406078c05584c30aca07c4a50876b10520742055c0c902ee060c03b83ab005e50ec0ea80290616159417e892123fe209c0f880f7015600a443640ab82ee0b9c1338183005e0eac03b943b05fa24848ff882703e20754014830b0aca06fc3c387ab018a193405580f7093a1afc16482092a0503260c1802f02ee0eaca1d82fd124247fc41381f1005215940df80c9030600bc0bb83ab00ee50ec17e89210f0e1eac06283c903aa07c40e6802904c60b141278137053e081c092830b0202146c096826d096104b61e78427025a205a0c1c029097505de014802f0d1500a6a91947d0051010e0a785b680530f54319802f171e00bc0b48b27005e00a417e89df013205dc021402987aa0b94a1d9435005105de09b8ab0808700bc02180771341010e0218169805e35540f1404393be026402182a912ea05a43c2874d005e26842f086e7135e053c6a189d282d338f44d7802f286a0dbc4d040438556529c017801104fe074c4cc896f078a38f40a787830ed6187402181d881670d943eb875328660592017c02f0166070a091ca95174504861fe86f90e1d04063978af881ef16140df85a30a361f02064c72f177902ae3978c86805f02cc23f8477005d025e1ab829c80971614064402f816600bc23f40438a421f62017c0b300860c1c01783af010a0b9c9e794370242118c055402f8166010c02583250f16040401787bf03de025c4278267015638f41ac87830ac61dac4c48c14812f02cc02181ef00960c943c5856502020c1c05e812103e6525c04e80970ef202643d994e901560abc1ac86d1064e3fd2055c72f17ed025e05981dd0087025ca118042812f010c33a804b008602cc1928101005e0e642468989269a03da017cda5005e0262021d4110166012c19283070086025c251943f1b5e0f3c23a93590a05025e059804b064a040404b8399184a178a04bc043075e0404059804b060e50fc6d783cf286e11d404b85870c15025e05981ab184a1cbc1cf84ed1921010e0258101012e0b140218099024604040258097058a010c04c80bd016653a440180ab0c1602dc0b1c20906b23ffa055c0b3184a117204bc0b30e6a02cc39789210f061dacaa3825280871594059839f049e025c26180b70086525a04bc137184a09da025c0b30156025c02581218e5e2e22025c0ab012e07cc183804b075e15fc04d93cf217e0d645f740aba3ee012a04bc04b28460c1c02583af0afe026c059809701321dc4080804b015607cc0b1824f058a0e7c05985e303560f2449080c509da1e341e786fb036d02ae0598085038a53a4401924f057e024c0558155034a01bc27193590c15025e397810100960c1c1d7857f013602cc09080970a4605a40bb8b1482d304040f9816380e204260418f4681374b2c9ed81ca812f02cc2f184a3112a06ac9b083c9018a0e7c162824f03e615943c1878702c61e7c3a182a10f5606c417b82f90c5618f414f809701360422090c3af060e36bc04281c5279e50dc23a8121162a13245d0412189e20c643f981f30d6e1a92025c0b3030607bc02581690132060c42781010166369424683d3060e09141b382c900e2065436684b105ea0f0c1048249036604843ca41b39aa64dc471c41959b4a05b43cd86eb20524f547b04183809605a404c8da5109e04040ca8da503061dec3d183d301ee043c3bc850d0ef61da41b382c900e206640c885a1028e2b6c07a40f7874202cc07b84a282d305a439780b315e105a6025802f020202cc0b48791095207843c54169809600bc080816905ce099c32687fb03ea1cbc0d941f5810602cc27f94cb0ec506ce059878d190e12a40f0416983061de4286877b0f4602cc0b484a3021e148c0cc4169874203de162824f013a21aa017c10101660c1c33a90db010a0ddc1ca82bf07b20df4017824509620d6415890be805f03dc39780b3060e2e245fb84d506b207cc017878e81ef02cc39780f726b22e8207bd4a1049e0fd2025c1010166012c0b4884f01ee07bc08081958166060c3bd87790f461ecc3978a291712043c04e824b063503de059830701ee123426182450b120fec24e85a12a5a431207bc0b303061dd43bd877923fe1da428689210bc6043c03882c90332168407b809d0e69060e2b380b3292e0dec2514169816605a43df81ef01661cbc2b38a290a4606520b4c101016605a424684c30a4605de0a593611e3a0a920b4c1010166) (ReplayFast.packedGroup 6 0x20cc00e8cc1024b004c04c8833003a004c04c811f1a460206040815082430074689411f803a0b0a086c2d11ca503de24393ae81d3112c34380e9068a11348e340e988b25322070c01d0e01037600e85ec815700745d582d31371029e00e8ce68123089c38c804e803f391402b4013800a004c964801e80c70014009801f062204e200fc0130252001400f945b26ce48542a1806307ba481c96d81a680c7007c0098005026604a427880a70341007e00e801328fe007c00e801328fe26e406e801d002651fc00289b911a202aa009c00528d20244417801300c61cc462e4063987e004e00294690026018c04883330a9a16b425981c7105e03843988d1a81c302c428e836321ed02c63988cea80c7018c0488013066615342d684b3038e32f425f8ba5195a147465a856b0359018e0488013066615342d684b3038e15c42c185791b3620bc00283b500c60b8c8f581070162038439880e913b604845af8b7116aa101c28e82db231d03a66438c91193e101c28e910481c3331463a86e9168606ac0a78cbd196a32b425f80e90a3a0c4a058c3d702ba1f7c0d24013816202442bc8d9b002620bc39880d70e72326409089e6816303840484013812215e4199854d002604ac07b926325f6139c0d3890526d1004e04883330a9e15e4002810d23ee071417880b104c2069c0d28013091e4c9ca468498821b502c04840b1905e043408f80b106f24f4a08fc3d7021a0acc15c9237246a4f9c372870d069206840d2812700fd02c60e280b100fe046c0d3410d87ae084c981935c8123007462c809128d20012048c01d000a00bc0868731023e02440928d25003a348c6aa8b64824b007469181250ffa50943738e0b1929049600e8ca906a22f92048c01d023e348c0178731021a001404888d116f632a4090c2db008d047e00e802f0e721cc40868005136227944f188d11aaa51843fe898712ee1534373814f0f9a1ee43d882af0da21b5496989dc821b0074002802f0e621ce40868d23003a0cba086c01d13c650d44f24005821a51fc00284f1024207941d793d727ea0fb42d6811b079e047c09294110966134a092c72d18b5048608f810d000a1cc4a3f8c3e823f0434417947f000a3172086c01d000a010c00f80548193007400f4043803a3162002c043066a007460d801d000a0b0c064408b803a345a002c01d00aa032402183070e26022c99292e3267e166c1f080bf028e0304996865d1a764bec37380051a2e007416683bd0daa041412794f710c6175c6464105803a2f3a064c01d0086508c66040ab8e72278a03bc01d1929010e02180770192043441783330b5a034c2a684b3038e15c4082873116e22d543f380ab16bd0416199854d038e20bc082410d80ee040600e8b64819301dc02180c9105e035e39c873116f9032600e873916f101de06b80770202032203bc07700860434064c01d183601de06b8043019201dc080c3330b5a153425981c680ef010c0648077105e1ce439889e681ef04ac07b914e81930e8c064805481af010c06b8101105e01dc0698731184e30343f3851d2071043641787390e6230ca03bc3bf0b1a0f8c06282cd00ee024c393941c8203007460d804301ae0e8c064c3630191035e02180d70202041639c87310b5a27844f384b301a6196c4e8857101562722080c01d01ae010c06ec73113c9035e00e882f13ad01de06282cd05321802021c30709e2035c0218077075e36bc41793cf010a16b435b812080ef010c06b83330b5a15342c184b3038e26d403b8cbd0daa2fec65a8ebd174901de259857101ba15e41da91eb020e01da06ec0d312e62cfc5a08b450da602aa03bc9b517f632f465a84bf035603a47514043803a035c1d18307005e0ebc6d79411010a50fca9193cf057e0ee4a1b804300ee2c7c5b68b11167218c436a83591c7e13ca03bc1ab00ee007408086d51846326c06280dc8203040400e8bf3170a053c17a86e906b20abca3d833e8203007406280dd192901de00e899313ba1b5403b40fb803a031460d40f782a606740d040e98ad61b54402885f109a136423585fe81bb0f240d583a3029e0bd437481d723fa1e0c3c387850e861eac3dd829b14f9035e06e80d7183a20bc3968c1e81bb035c06e80e9105e0ebc07b8b7d279e19840828b3a81ef20bc3968b6881d3037406b8b49105e1cb45a540dd81ba035c0d580c5079203a41d78daf27ae20bc0498085057e4f3c07d80f7192e0bd40eb87832a362f4207bc72d1a361b542b580f717a503ee8fb940a81ef093c49d40e981ae038641784311985037606b882f13b61cb44ec40d7803a348c00e89b913c6548c39689e481930b341de8e8b26c102ae203851d20cd02a600e8c1a80f700746914077803a261c4d8839f09e501a600e895280ab00744eb404b803a3492021c01d13ca2dec618849719520314186402f803a3302014c159025e047a00ec05503861cec00e8055008600a4017840307b6078c2cd807b01d202a404885fd267d0076025871300aa010c014802f08060f6c23781e300f60f7400e937503ee0842025c06900aa010c014802f0b3a100c1ed820f03c616e400e809907f21ca402583fe80d300a44da405580aa1cec0b4804300522d0a021c73b008600a41fb4055805211fa021c02908fe00a402180550ffa20fc3768077093a02ac03480d68157)))) (q (q (q (ReplayFast.packedGroup 6 0xd6ca39806308d2002405387750f6e02dc41d826913be1b9c39280af071a2d32057cc07015e33b205bc06308d20024340877523fe010456b816719e24edc5a786750a6a02da0b3c06308d20024053877523fe0e3409ecb4d01634edc675406380c616b404280b10e161c4435b813c816302c40318167067a33ac3968ce882cf02c4a058062816302c403185ad010a0104a0884b30d6e4eec1a880bd1fba3fac11e8fe28163021403185ad07565154a22837f07a2059ca0886b70dfe416c38794750161059e2479445190251541e8947d1882059c67580990a3214fc3968b5282cf5154a2283d100c616449f78545106e059c19285130e1e057c93a41678e0a02c63f9949b064600f4983406380822b5c0c180631c4e1dec3d1809d04860e940428167062d018e1b981688083018c0c1807b06f601042bf9333020e491c049806323ee05a412183af02e24f3c0bb8c8106b20bd416040638b5a0dec4179447008215fc9f7942319d6320404c86e9000647dc9eb84b309164d1c03194690a31018e29f912d16a618ec584404186f602c41c780a727ae4fd402082e7120a01fca118b4d017615e4a2393ef190202640bd8063029e0024a6789c0871f508c5a6838f075e02c4a1d942301a616d44e0438f81620ebca1d8c04816333a405880a686f7025c65640b18d02502a04bc0b107220dec05387ed0b260e3c04b83e101c647c482b865f0b5a189c6b4842300fe34e21c8c0b1105e029a1c7c73119d6029c134837a863b1c2c364870e83af0c740eb422186b2158a0c9c10727ea0882088c51f0222064ca6b438ba88a32040ba92ea869f0d3c4be417f82fe00221b2c3611869045e2a785a8803b00740ec81f1022e09321a8c3511195059616d810d038a0d941cb83f107160262086c0c9008603ec1df839706ca0e3c0b283f10f9e02648ff810d039e4a640a48076871f0b34054438b8c0a047a04bcad7169a16ac4e08cdb0fda320478a87750ed630148ff87d1059a4d8404b809908ca311a1bdc73919d10dde20e87af083506d60da82210d9d0dce02a941100f50dc6a5d92330bfd06fe1a381bf1f8d0dbe0f98104836f09b410481b680c34b8c030933e868f03ec08041c7840e07940e395350489074609682b281570b6c05541bf909606fc0e840cb81960e4a1a2d24509110d0605b81f4803b0074021433f85c6497a180cd6904c109fe19f834506820d1c7d142638296053459b41998226147c0cc41c58192010a0dfc1c504fe028c0df41c5814202740e2415784c60c040ab435184c60d4439f809d15a90dae1b584d0869b276439c834c8247212c091809d158d0dae34e804924090d46425873e869b1cb44de42f186be0d9413241378c4a189c09b42c7899e0bc2151ccb7013e2b2a14cc2c305320b1c151434984da09941cd824a868f0d1421f8fb4868b0cfc1a08455087a3e921a0c45908ae19aa19fc65722d2116c22291d2830f42b4891818721f90cde2a285a6866314f49098a2a865f0dd4709417f8cc60cbc0bf818b21510cbe7aa81811e750c9e2c883258a1e15149f74321a7460692158c2b1035a0f2410340ad8dc21f6a03cd28b24e210b4056800b00f10a5614a84bd1ef90a5614a8451088a463218fd521063e465c22d9198863f1114223919e863b1fb4530431b8bde1af20b5c58d26c214cc3c1806f0ed6068c0d3413ba95205aa05bca9b021e0c6c08280b7162604ec2ba942717ce0f342c7944117be052caaa413b9536041418d80b7021e0c1c0be813f17b242242958bba816f04ec5848a9b021e0c1c0be85ad12d612cc05e80b71faa3fa409f852528822c3a09dc30702fa0c742ba93e9288216b42a684b30132052c18f869309d204ec3e5431f817a2a6c8548fdb0a4a227439f431d95360c1c0be813f1796043c844852b17650c6e0828595060e05f49f4813f010605e218bc0a905ca01a218ac3a5287a09d2189c0c900a90c469e7837707b10c36009883301310c2e04e85d2831b0c2c293818f031a3cc2185cf3d2166062c83d43018d1a027457442c1873e093c16081f3062a09ba17fc03b00721a620c4c18921150bf617a810f29e90b3e167853285ef00fc20f42f1889e492c33e401d803a2bd2174c01d0c61002600e80088487007412142d9803a5092168c01d2a650b0e00e924c85730074a7942b1803a3b52157c01d11e50ab600e8a06854b007450b42a3803a264a150c01d17090a7600e8b1e853700745134299803a26e2142c01d1a0109fe00e89cc84ef00746944273803a2fca136c01d1585099600e8c3884b7007463d4259803a32a2129c01d16d9093600e8a728497007464d4245803a332210cc01d1a5d084e00e8a8e8423007459c420f803a2caa103c01d168d07de00e8a5083eb00745c941f1803a28ca0f7c01d18c1079600e8c4283c7007463741e1803a29120eec01d14fd076600e89f683af007452e41d5803a2e7a0e9c01d1621074600e8bc4839700745eb41c7803a2b3a0e2c01d15c9070e00e8ab4837f00744b241b7803a2aa20d6c01d17fd067600e8a6c832b00745f24183803a27120bbc01d181105a600e8bb882bb02e45e04151810e0e3c15c41398e5a2d2209bc7150e2e015a09ac39d058e0da41c8412f825e04ce1ef93c4825f0ab4a41412d86ea4dea095c01d173e1ba45ee4129803a2bb2093c0130132) (ReplayFast.packedGroup 6 0xf4ca2a8ae1177e322467e8c5303520e941e186d509e50c7617280d316ae0b9c18d8319017a03145708bbf013a3f1a18cc579000a0c6218dc2e5181d0c669f78098861305f403892cf1e2d0bfe06280ed0fca1d9429b852e85fb16b435b8fe90e1e3fac0e1818f1fca4f8478142f785ca034a178c3a528c50b060a792010b9d0aee18c93e525990ace171812d067d0a7e924828d851a444488f8193220d0a5601f8376851b0a340e1823b22050a36887819f220909fe9f785450cca4f841f2427ba07240d40c9903284f30ec414641178a8e045a138d1912332064c8cf426ba31e070c8c6426797fa0b244db426584ca09b42bd83490496094e1b6947280831144020424388a6010211dc44f008101d603a8040845312840204225889a0102101c457008107ee292804083e3147402041e1888e01020ebc4450081070e2218040836b110402041b3887a01020d1c43b0081067e21c8040832710dc0204191886a01020c7c45b0081063622c80408317115402040b3872e02ca0bdc68d02f504f6937813c8313508c0804185a75e0c6a002c2930009040e2848102828317a417b413f874e09c2086d2492a9e03a206ac5e90ca902d6020829523ea0c7a00bc01709021bd49f78327243a1992040c4490081005e2f885d900d2020437a8003030a01540a0859701aa518405a82bb01a60d1c1ba8189021a005c93292670672407a086c13f23d6406c2bf8009021a083c0898252831308440b281e0827f04fc00e901a81030204034411185e204420a0c3130b2e1bd43f685d90312062c2d28337076605020c5c465061212da0c4c2bb06ea0dfc23284810dea32bc9dc870e830b277c01741838a5601020c0d4231066511c0ba407380e601020bfc0090b5a12cc537872d0c2d05ee0ab8bc882ef0b6c0bb417985a60b6c5d1417785ba0b24600416f80b65264908817282d305e40044167833e05fa0a8c75f02a206040c58f3e82a3426c83e81851e6903a607480408003000493c93ab08fa1ed209ec4e126220aca088c1e106ae07c205bc27f008102c61818150815f11c402040ad880e0102053c08f0a81025e12481b10f3e1e52037d04708da3fd202ec1c303e60e7c149806f1cee06dc13681b309d9016618b829306e60bac189805526e20734a60806f00b244e418b83c90d6a127415f8fc71a9609ac3c0405980b2493c25a405981060c5c149837305d6004c04c82ff00fe017c02d83af279e0c4c02a83c90d6e127415f806f012603c43b287670f4e1edc28a86e700c6017402c406383aa07040fa405d8f3e093c1d3829f044609ba02cc31700ba0164005837303fa01540628b008083025c65680a7015a02bc031804115ae31041c681b4815b02b46238169015e01042b08ad6815b02b4057804115ae251c04980b10222363c4e18f151c4e33745da872d016e33ba088c04115ae02bc4a3809300c6002452c894b1aca283c3968a5f016f1314173864d025902c605880ad014e010456b80af128e024c36781070756018c0d480b70012298452c894b03ae15dc2c9883b07aa277c94a86f31aca32048fc8099141e09ec71e858d097e191c38d86910f0607ec42640b7815a029c0208ad7015e1b3c08380631b1e33c441d87ed13be0cb499c8083031902b60208ad7015e068c05680a6816302bc053806300822b5c50185610d9e363c5928107015a2d3a057c169014e02bc3bc88070eea47fc031804115ae02c40bb80b7164a0ea41e9850b071a051c0c9813f1892044425383830e320fb40c483ad03fe08ec84040b7816231042788063288a2ccc1c540b1815e02c405b8c4b1882059a05bc13d075602dc64086fb05f61c3c5e386831f16184c0b79281040618a209ec9df014e02bc3bd876900822b5c6288b2527de16b42bb849d0e5a316c33a899d17160d3ca5240b793be310409e8774816302bc3ba91ff039a059c4ef80b70162320205bc6fb0e1e1c2c2f380b727ba2f1c3418613250a0b9431440b78df6277c05380af0eea47fc6288903028e174405b416780c6312c1d593cf26720e2a057c77523fe029c0b380af02d233940bbce3d0ca205da057c0a700c602bc00485c9140502be05380af02f6060ca378cea83071de440380af014e0e340b380990e5a0ca4677417b815e2d4c0bd872d19d505ee0538779100e059c5a8832927f62d3a0bbcc810fda33aa0b3c1671902029c057804115ae0c1c03189df02ee0024087835b02f6060c1c6813f2109060e5a9872d16a905ee3bc87b300822b5c1d082fd06b6043c17a850d0eea1edc0a483c5067608940c8413da3fe04f20bbc309014d059e05380af060e1bec387870b0bce51041f940af814e059ca2080ae82e31d8438740af80c602640578a5682d3018c52b40af82ce02bc053877523fe1fb41c68ceb0ca22d320b3c0a7060e1de440380630326059c0b4804115ae15cc0048a5914b612cc36a8371097e18d426c840525c105a6053830700c6010409f819306ce42120b3c30700c6010409f80a7032602bc133803700120d4405e8fd91fae020c0c78f00816f164437d851304f219942ac831c815f02bc64080a70eea47fc0318167016e0e3466d87b723fe00dc2d5809919d638f41e38a0282cf320417a806300822b5c1149472816f029c66e8031006e2d3c71e8cec815f010456b857319020bd403184690012)) (q (ReplayFast.packedGroup 6 0x12cc0304039814e519c0938045007201fc05c80b198da018204dc09b20ce41b40cf90748137026c831823b20dd026e0c981c320d1016604d80ad05b62fe2022c045014e519c0938003057e016405c806109663d4a02cc06f01be0afc2d982db019a02c402c40cd857e3d4a058c4b3017a02c47aa80c39ea2064c7a7406f85b61b4a022c0a728ce049c78b80eb0186011425980b900de033402081d7031e418c93a9068819b419c12181a320ea49d4836406fa75220d42dd927100dd0116838804103ae063c832906b20e6011499a80372a9d030e07582bf00c605dc06190710082075c0c7906520d6370c83940c3816203348338243034641d4061906c819b01040eb818f20c641a4061c7dd0d2a0adc09993e681630954243828901720dd46d940ab85920b4c15040a7a8ce0b6c01740a187ae395c71d80c1028e02c204ec013013101be81a81e12075006e87d91628007006c0378003013a0c04344409d85b6000c1648bfa81370b6c133401b800601bca02838d034a490c15f80850132513c16d82bf04ce07c400d40979eaa03947f440718aea1304a0a80a70abd01be15f80850586000e0018067857e0214030406385b60b741698bac80c30b6c02c4029851a012426f400388ee000c15f802900bb0b6c02e40298b5a31b41ee815b280a095409e838d030a1b141464003857e0af404280ab0626049c04c800302b200a40d281430341000e15e83dd04aa04f46aa808505b243cc87b84f709ea428c0019269039219b414886ab036643d202ec2d31749016616e8cc280a716443da401d80b2007402a89db25261abc0294059803a0b9c17282bf00b201740d583cd1306272c4c88811074e093c2b780610f3a1e8c3e188651b76018ca23896101460c5418794451341018e00e805d03560b9c4c182e5132201644e582bf10220e9c12780610f4621943ce83cd0f8636ec36882f3135e10ac4d083ab0dfe416a030c05505e209d425c896080bb016400e82e705ca264402a82bf0796260c4ba89cb10220e9c12794230d1215bc4b080c10352028c178831510ba4f043ce830f0f4e26841c49445135d016600e80550966014e2d68054804715cca889496803b0284636800585ce0afc18b80bb060e007406e8005049e008c6d280e701da0754031835904121ef43cc80750491008e18b8005049e037405d830705ce0b9402c81d3018a0bdc815400581ba007405d80a105ce0b9401180e7000a01c417282e701760c1c00e802301ce016406e83a3062e033410980c501a640aa011c0dd003a02ec18380a105ce0b94011800500a601669b881ff03fa4eec6b48075068e3caa029c2e7062e02ec00e80dd07460c1c172805900a60aec066805c80b339dc033927c80a711e40ea4005862e001404c83070afe4ccc08d830502be0ebc04d8101034a0314a60805900be412c86181b32091008e172942306fa008c0d481b71c19008e00e8da501760e8c18b82e70046075407683c305ea512c0e04023a846037405d83a3062e0b9415f8023036e09b41e182f506b24fcca8d87930f3a1ea412481b101b20e22011c0a105ca0f4c973942301ba02ec1d18317057e0274137879d0f4a4fcc8f993eb049615ec02982b90b36018421182470b5e4cb4011405385ce028405d830707460c5c15f80dd013a09bc3ce93f30f4a47cc9f5824b028a15cc0de82af0f421e5c3d381150f86083417c830f027e18f431b825100ea025c1058053018601bc7b040ed8dce04ac69d819481cf0b9418840dd85ce0dbc05d407185ce041200ec317003a508c03882ad018a02ec17382a503e60ebc18380a10afe026c172808300ea034c78c407180ea020c173801d075e02ec18380a10afe026ca11831705ca0d9c7b082e9018a034c78f401d803a02ec18381f305ce0a943408340803b02ec1d18307062e0284173801d2a5a430c0388108819b0274066407181ce01c415281d9019b06c49a68e26803b02ec18380a105ce1ad404180751e8e05149dd93db003a1fba05dc3130085028606683130d020b9417380a1017a0bfc42580bb019a0c5c06e81c5109607cc07640dd868207d4004831106fa058c0ea40bb85ce0bfc050884b017a01d478182e701764f249e385f50e2102ee03a80bb05ce0bfc050884b017a3c1407880dd1fe903c617294c081bb02ec17382ff0142212c05e80dd00ea3c141728fc922a2430c35786b71ff24a4c7fb87e704621c7c7f994291ff903b67ee93d527b24dc47ef8feb04663c0a06ec2e701420b9406980bd037d02ee05d80cd85ce0bfc050884b05ce02f417e40bb85ce032406e80a1062e031417f884b017a0b9498f40a181760c5c17280cd0012001404c94e905fe02ec18b8313019a00240c4800501320b9c1728803014207d49ac81d481430c5c06282bf0141033605d8313062e0bfc17282bf02fa03c4062817300e2508c07680f50126127434c89cf08ce03347f34173862e03141e482e70eca1d9c8ff879f0686351c0e78099029205cc94c821b032905ce10d81d481e3062405dd42305ce4f5c18680bb120a4b3c0048071106602640b98f3b288e098a050c0a104361e943a8822900ea03c217fc31900120c6c17382e5057e0a145df8071061202f457083a5013a0bfc5ab868920523c0a184d42327ae034c5ab80c506110c66142831b06320b9c18e9405071a) (ReplayFast.packedGroup 6 0xbec01286b10c2604dc09692850606196202cce6700b2018c0344067825208b40e240518626010c017808b0122023c0338055000a1cc402881dc81230014017809100ce00bc045869f00ca04a2048c73104b1023e1898055024e04a40538005005e03ac0f1821907360d8c129406780aa019c002808f04321cc4122408f838a04a400294bb0ed61f4401782d10375019e0178055024e00140908055000a059429d400580aa029c002401380e617aa002c0670626023c00b8099000a004c04e82a90252024405d80470906092a048cb610906083a009c0670626005c04c8055033a05945b0820f0ad61b54a8f811301662022002c08f00aa019c009943501a60d1c82c8005005d004e04780170132019c03181e5048a081c12d858d038e004c28381f6811f005c04c805500ce023c0f88b61049a027405382a90252092c1898e3d03de1e0c023876b048a389c1b981ca811f060c0fd8276811b0d548c34079803a54a2033c4cb25c6051c99f806300aa0c4c0938097014e166c1f081af0e26355469d8e930eba4cb43738103011e0234076802f0b020b64132806714ea095a033c2ab052603e4326807900ce125203cc0970526197c189864d28ee0a2ca5e80e30be6105c99f82610121019e034829301f202fc69d861507c2193435586af00f20a2c9d5829900cd03e6189834701a60aac04b82d9206103c642c821e80cb0cd403240ed8e26166c2af40cb9e96032c870406580ca508c093805480cb0cd402a807b28460192075c731005d01be037812881cf075c0e181931e9643a499b90e081cb1aac25b40dfa326466c0c991a081bb468c8ce81932329030e061804103ae440a06dd0f71e9a010487840cfa30a461c0c99188819b03348e18f9303ae46f2066c0cd0082068c8e840cd9f42064c7d740cb8346438a063d2fd280501b60a6806c814b195426e85bb014a005493840c1a2423d640c7804103ae44a488480f9222502c61b48361157502962de8413080102867aa81c31ea101867ab80611ea9026e2a1854502e1025e154806880df043c0e2406d83f601cc0cb4063803a0212018c11100c607da011c009033a025c2d5819d012e0024259803114e229ac0bf89f300de28444a680090ae60ea450283cd003a008ca4b8a210eea1dfc8ff88691206026c03686250c4e0282037c0090062281400e84b30baa197429f806f147d025e537872d012b29c404a819d095e005c04c87ed012e026e0638a04812f1ab400b87ed02ea335a04aca71033a00242bb8855033a005c00483e10fda15dc2cd8713012a11f45b74095833a0f849e28095025e00ac00b80bf25ea020c057408d835e0edc065406f875a0fa2033c27104d6067c11d919680cb132c02c404b8782012a00fc0a5003d018e088825b06b6079202cc11f005d0146a518099033251441944045808a13e427d906c808b245c81240398072009c03a8f4c8073006c15f80a700720b6c028804514720b7416482d314a6287c50684b3006e09a40f685d50132295428b8a0080a3006c004804585b60d8463a403985b60cc49098364804f020c00dc027003600e40019225253d009e01c8f750037009c00180a728ce049c01c801b008a0afc03386810966014435586b100c6019406d8059011a034ca6a829300de3e547db847302f204b40e4406f9e9e064c0198fa71f5211cc40f85df0c56210442388490fc6180c2088fad099a1c147d54059857e1f749d082b71e5a3c8478d829700b1019603182bf019a1f749d082b700de3bfa031c0e501be018c02080cf27423f32031c0e51fa640449d080c080a3006c02880e500c6026c03240638082063c80940518036018c04b80b101a601bc02840b18fba12cc13480dd057e02c402e40dda7864a2c30d80d901ba1c7c16d8a4f045503767e0823b1f3d03667cd823b1f79018e03180651f2a067c7d1406380c6033c06c40638386064c03140d99f2208ec7d240cf81ca01040eb900e8183068c80a409b81ca090c8084065a02e03947da40639f2e0394809406184763d3a028cf2104763ca2013d46700c2519c02e80a700064894a33803900360afc01386a70d6201440328e77219901463589225227e1ffc4af806f0135009e0019225057e0a2c89f87ff016201bc13d401b80a20174013806309660afc145801b24a101961438375067d018e15f8063096e12141454027857e36a493c9477004e12cc9c5817680a30afc16a805d051649e434b84b302ed0116032803900a20114046c08d01be0302022c04500a21a8414640c1857e401404681d701ca3f3a022c0c1014e519c02240c180a2019401c80a728ce049c00182bf096e09ec06d806f056e08e4058c95f04aa0742046c2bf200a033406d8f2303263c82028c0650072029ca338003057e1f74046806f00a21304924954f0c110146053946700720194046800300de1f742ba84e709ca4ecca20924900a102363ee8575057e10a416f82cb056e1644260813b0d3901960538575057e00e4214800301621f749e1806501a610bc06792730b221304046855f070a0ad2058c0c10072029ca3381270006019c25980d3244a09a416d80750162033404f8a4f168231cc2b983a9108a1e0c3b581b9020e4d0442884c1187a088404c40cd9e163c340c98f108163049c5644039a8ce049c001803908c2029ca3380b0808b))) (q (q (ReplayFast.packedGroup 6 0x2ba05ac07b012e02cc01b83210d6e02d201cc119006e190401484ef084201ec0318115020200e409782150d621c1406e871901bd04be210828c823300440d240fd893a01ea068c2630131013602680d081f702543988a4a809b12940a5804c818f02847ab40c18b162752052c67916c1014e9d58f5e800344847ac81d70002444a027ccc50e72349a000c001009e3d641219128809f553c04b807900ee0302000d26b045e4424052800100a638bcaa792750016013c7b740a58002014c7179109001b157404b80a501fa00340059271023216ec20c84db01f5014e7798ec30bd2077a027c05308fa01ba000c12f1f323edc0c58fb31ae638bc000912f081e013c30d9403014a49c400580fc809f01dc23e80c680033edc0c58fb30c4238bc9358133012e0004027413381324f4427c8f42825f04bc88440a5814a1d02097c18f0c4204bc2708638825f063c0c691dd1c5e025c000823f22ad04a682a8150824b40d40cf903a80c3553c023404180c20104121818f2209047e34992a480830104030411b8d26059a020d11f0082441a050c0a1031e078488740cd811201bc2ae4089a3ea1064360841b0b7616c405b407d812e024403e4007819a001c066811b1f2a06447d1400f823e01ec25b8077008a184c306860f0b8a16ec2e382ef020203cc04c88bf001e04a4023400f802a480c007823701110116092811f00f6183c08080eb0482184c306899f021e489409087732a160264022800f80b6003c03f4045808a04ae32d872d0edd0496023811f024a04a62478127a64e069a092c03f260e4c9c247412185d618b41e89226823f1adc03d411b819a06d411291be822701dc03c405f80be01ea043d033207208ec81d405f817e01dc25b403b80ae021c0b040298052025c02d805f0226151403c4029823605f403f803b0052047c8499091212a4c3411d9096823f13c408f90f1058e43da08fd0f9261a43ca014c07f0c8200f401487dd261a1fca014c03d2182190401486a10446434208dc097023614449b4411ba75632ac860811b195643ca08dc141195608f48884015801a005403f40ad815a07c4882402b8bce00ac38541178be61c42008c27f0021045614a801082270f940084111a6820042029c053002101c60388010821f1724008410983020042082c17f002100de01b80108207045c0084101864e004207ec377002103ee1b5801081f30ccc00840f39b360042076c7ed002103ae41d801081c7085c00840e18fb6004206bc843002103266ba8010818b0e3400840c3a7a6004205fd3ef002102eea20801081674fa400840aba8160042054d4050021029e0ed801081474a4c00840978b220042048c5750021023e2c980108117165400840818966004203dc5ad002101e62d4801080ef15dc008406fa5aa0042034c61124d64a2c15b40678146257202cc0110aa215242d4405580e60d32028d0f7214613dc879404d81ae04e45a5404b96fe07ac6b8401180220152023c0c31eaa443c0d19104805f1bc4a8040118022018c03d4011805e047c03d8051002201ec02380c900a200e416c839d07ce1f443b5804b00ca038c09486dd0dfa1b3c08384eb08260a12025c07b002e026401c839d008e032416c83e70f9e47fc03b8e3d0201011e02583bf077a0eec02c8d55286a0842021c0430af24fbc0338043009a0b84023817f27ea20bc00e8075284601a2033c04327ae013414182e1008e05fc049882f003a0afc03a9423106606042d683330cf6026424e85830296019c07990ab215a1a1420440698cf6034c147818701fa05bc7ad4067818a2c0c9b0404d803a51a41754047861a010e00e8068806b01cc6a54031a9b6251a00cd3cf26560062003c203036602047c84005800e09a400284b500620b94a1d8379006900c60038269005e001c1348055008600c418981270252234403b810505b21dda021c00704d211dc02a871d005e059404a4035a04e07e2018d435000f001c4178063002e02642c68007006212cc24e8035077e011c0218c0e808f001c25980630062005c04c8035008e2a9437e877523fe38f43f68bee808f0efc2c6849d0087031416680751a9500d65fd8cb515924d8421287828063001c3f6896100c626441e489b5135e0ea400b80990b1a0b02003c007014e0152003c05501921c7424e8035077e001c094809700ce025402a8017013205ac12b804704e5001e01a83e300aa049400380c50151001e0e6803500aa03240928031093a12d406991f7206640bc05d8205000e121c0264035806a01e4017403580aa1274094802f055603ec048403180860dcc04b8031035a096c02a80c903ca029c00b84c9006900c60e6804300620dcc02a80a7000a1014047809701920b6409483a905620f9c04b8055014e1f3c8ff8017006a4d8471e82728063010c02a81cd011604a415580c9012e0ac401880ab033a01cc03780672632052412d40a981520a6a055c02f059a059414d40a982ca06b2045c04323ee12d2021c00500aa127407d80b3015602fc05d80a9074e093c0ce8055093a01cc04580f501920d4c3b2804325320bb403b40bf80aa0afca9480e08157015424e8129015603ec18580bb85421e0404582a48167015407d8405014e023c094809186160412047cde10139022e039853280b30a7402c8272804b4f94940800b29da) (ReplayFast.packedGroup 6 0x8541d6800c801f003c008801a801f0c8400180850056003c31440118006017a006d3710fe5002e0058d1b000a349c06280b300f62da42c1849d13b6003457883af00ea010c16783ef07a2307a006c07b13b612740058d1b0166160c2a680c516d202440028d270ae6003464c814f078a38f4aaa8783020e1dac42f80e11ac2525c3688c5d17a60d14a8c8773012a1a6c0b58c1e801b276c0028d27279e51141d68c5d29662f4a005c0051a4e002c578800d19324f3ca2283ad18ba2f4c31d8370801b002c57880051a4e00345b48c41021e31741408d04801b002c578807b13b61274a9a8e3d18ba1e0c1d583ed010a1dac1e882bf1b1e307c0b58094801713c404e8065020a0424a2380d11d05001e000810d000d0026000800300de00dc004808901fa001c00580830029002e000800324ea4c349d18128800f00040018083000d001603d800181020004001800900e61b8a000c00100ca0012000c0030106005c00e800b136a02040018009002e001400e8f55030607ec04c800b003e004417181af0d6e1ad4000808b0546130436b80f1196a11cc04f8025001a02c47c2401f8016005c00e8ac9003a0afc24e80311369002e0408005035e005c35b86b500021c6400180091eaa07ec04c84230e62007c057927900160b8c010832f004a1b343cd816d0ed9009604086b7015e49e47af4021810249e405c80f72642038c2f9935b044d002e05e817b0015007e0408005035e005c35b87310d6a000400180091eaa060c21186af24d6003406c801f001602f413e810a803f000c004868102ae0da47c285df006611cc11a92fe801b49ac025800c802f020400b801f004249242ae80408043000c040801f0132005c002808b016600240fd80251ea9007e00b800501160204059801f00420096360828c8043005c063801f817e00e402c8005011606bc0408003014e08040108555205235a4038851301fe059a00bc005011602140408079020602448fa8025004e040430786b101020394002808b0c4e005c00f4027800a4e8c9d080a6803f000c04186ef0196007c4bd4025810200140458079012247d4001954f0106011a005cf131e2234f40e1823b1e1a00347854005801600a400280250082020407286b700d2032a012c2bf001600a40028081008203940348046802f025c04080e500d2189c31286ef0075002e0018081005200240058017083602ec04c855d03f6028488f401780520124001808102d1002e040800323ea035499a80bb02350016002800b00c654f2005c063000a002c5b487311685002e24e8003010200240138073000a2d0c012800b0fa614340768b3706be01b400b80c08017002c5a1402581ea1da43ea800b873a002c0768b36800b009c00280250fce018c0018081001201cc24e802d01ea331460f87690faa04d2016c027000a009403182db198900960318027000602040048073004a127401683b5005e03bc04980c2805f1cc4369402d804e163c002806304ba000c040800900e612740168533006a1cc4354402d805a0b6c5d2402d85ae0b145fd402792ea00144ed8063005d00960128027005a018c002865b005f1cc44da402d92ea009e00180810012009401380030102004c004402783f6060c06080bb01490096069800301020024013802500e636e46db8f17001a4c340434025804e034c04080031b7236dc0069033005a3f1c05c87c924ea0094121903a805b36dc0408db9001a40cc4e58473207a1ac40434027804e00b406980030102002401789d503f640e2017d035005e3c5c0eb9038805f01f4360402d805a034c04080031f8e40d481987c903463c5a016c0d3005a009e0148026805b02044e5903308e60494358903c8053000c041402780060204004807301a63c5a012cd3f1a82020400692751e423ca411d8f26802b03a406680b680170eec45540038016026403d80150102000c99b80d5034d000e03d801500520144012807b002a1aac358800b013a0204029815d0006014c005807b013a02040ae8025002a1adc35586b1004e489415b82b30ffe07a44c1402780f602044e58053001602740ae8025002a1adc35586b10152031406b83dd0d423d8c0e481e9015a2612001c00300ba4894159402580f6005408186b70d561ac4016805300c600f4028802712f61794145812d0c4a0094017801e80a3002c03d80152a9e1adc040805121c500f6016805300c6002c03d80152a9e1adc04089b5007a0234028c0e721cd00f6031800b00f60054aa786b70d6225ec145812d004a0a9c01e827900fe0e1c02d805106960d744d740538016018400a402d801601ec00a954f013a02040ae804680531adc04240158016005400dc70f0e22500c09380ae802b01ec0408711002a00fca10401580160a7a008c1231396019c4bf400b812e02cc01b864100221b048fa92790262106c20c85ef001616ec000821d0e32089a008c015017e06940088015007202ba00ac011025e00a2008c07b0036190404b86250c4e1ac435586b7010a014c98680150206004408086ef02aa13bc382803b003e00f44bd832b005a033a029c0db00f61adc04286ab0d62189c312801b0c8200b40f3805704be069408e81a6805b19fc4d483591335006e320801b017e046401680398866026a016c039016a046404b8641017e151401680b300a6)) (q (ReplayFast.packedGroup 3 0x25c04c800901f60004045808f009a07ec8544009812e022c08f80fb013207ec047800500aa3d52003c009000e47d409887108023003401140038006013a007c0030e5a1cc4661400d80f6005c0068011001e49241468017022d003600c8011001e005c00a9249051a043c0078085007e4cac00b800d0006489400d82e10e1e1854090401b801e48940089249000604ac81a903b038640e200cc017002a01dc0078011001a03cc912829100f2511400d854d07fa1fc40a9801900b6066c0358111106a391a00dc38106f20fb200bc085001e004442b802b008a4de200ac003096d0036042800f014603aca3e945d2652) (q (ReplayFast.packedGroup 1 0x1a001c0ab0226000604b8099000a00044ec872d0005000604b8001002200340fd80128007025c000808f00163482000c001011e000c007800180f6) (ReplayFast.packedGroup 0 0x10166000c00080f90192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29584 : (runProg 6 (evenMask 217) (s29584,get4 s29584 0) p29584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h64 h72 h80 h84 h92 h100 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s29584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z6965,(R u1 Z3 1)⟩,⟨(R Z932 u84 84),Z4926,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6272,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4047 u72 72),(R (R Z7188 u16 16) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨Z1135,Z5053,Z1135,Z1135⟩,⟨Z1956,(R (R (R Z5664 u39 39) u100 100) u103 103),Z1956,Z1956⟩,⟨Z2840,(R Z6468 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4531,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5183,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R (R Z5791 u39 39) u103 103),Z2212,Z2212⟩,⟨Z3044,Z6714,Z3044,Z3044⟩⟩,⟨⟨Z569,(R (R Z4803 u72 72) u100 100),Z7623,Z569⟩,⟨(R u93 Z1490 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u126 126),Z6032,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3460,Z6824,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7056,(R u65 Z32 65)⟩,⟨(R u20 Z990 20),(R (R Z4971 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨Z2628,(R (R Z6318 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z263,Z4155,(R (R Z7293 u16 16) u80 80),Z263⟩,⟨Z1170,Z5101,Z1170,Z1170⟩,⟨Z2043,Z5693,Z2043,Z2043⟩,⟨Z2859,(R (R Z6508 u92 92) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z491,Z4608,(R (R (R Z7469 u16 16) u80 80) u108 108),Z491⟩,⟨Z1350,Z5231,Z1350,Z1350⟩,⟨Z2247,(R (R Z5827 u39 39) u103 103),Z2247,Z2247⟩,⟨(R Z3237 u61 61),Z6738,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z7668 u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1506 29),Z5453,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2452 64),(R Z6074 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3530,Z6848,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R Z7079 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1006 20),Z4995,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1825,Z5601,Z1825,Z1825⟩,⟨Z2757,(R Z6358 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4251,(R (R Z7402 u16 16) u80 80),Z300⟩,⟨(R u20 Z1202 20),Z5132,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2110 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),Z6550,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z509,(R Z4734 u72 72),(R Z7517 u92 92),Z509⟩,⟨Z1384,Z5259,Z1384,Z1384⟩,⟨(R (R u45 Z2312 45) u61 61),Z5960,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,(R Z6772 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z716,(R (R (R (R Z4860 u39 39) u72 72) u100 100) u103 103),Z7736,Z716⟩,⟨(R u29 Z1557 29),Z5474,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6124,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,Z6872,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R Z7124 u92 92),(R u65 Z125 65)⟩,⟨Z1091,(R Z5020 u100 100),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5633,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z6424 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z360,Z4427,(R (R Z7424 u16 16) u80 80),Z360⟩,⟨Z1229,(R (R Z5157 u39 39) u103 103),Z1229,Z1229⟩,⟨Z2180,(R Z5757 u100 100),Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R Z6602 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,(R (R (R Z4760 u39 39) u72 72) u103 103),Z7558,Z548⟩,⟨(R u20 Z1421 20),(R (R Z5285 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2330 45),Z5990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,(R Z6795 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z776,(R Z4888 u72 72),(R Z7818 u108 108),Z776⟩,⟨(R u93 Z1595 93),Z5498,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z6190 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R (R Z6934 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z6986 u92 92),(R u1 Z18 1)⟩,⟨(R u20 Z941 20),Z4936,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1733,(R Z5546 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4075,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z221 65)⟩,⟨Z1143,(R Z5063 u100 100),Z1143,Z1143⟩,⟨Z1965,(R (R Z5672 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2844,Z6476,Z2844,Z2844⟩⟩,⟨⟨Z460,Z4551,(R (R Z7448 u16 16) u80 80),Z460⟩,⟨Z1309,(R Z5212 u100 100),Z1309,Z1309⟩,⟨Z2231,Z5798,Z2231,Z2231⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z6719,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z579,(R Z4809 u72 72),(R (R Z7636 u92 92) u108 108),Z579⟩,⟨(R u93 Z1494 93),Z5430,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6046,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R (R Z6832 u92 92) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7062,(R u1 Z37 1)⟩,⟨(R u20 Z994 20),Z4978,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z281,Z4170,(R (R (R Z7300 u16 16) u80 80) u108 108),Z281⟩,⟨Z1179,Z5110,Z1179,Z1179⟩,⟨Z2048,Z5701,Z2048,Z2048⟩,⟨Z2870,(R Z6518 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z497,(R (R Z4635 u39 39) u103 103),(R (R Z7474 u16 16) u80 80),Z497⟩,⟨(R Z1356 u92 92),Z5241,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2255,Z5838,Z2255,Z2255⟩,⟨(R Z3261 u128 128),Z6742,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4838 u72 72),(R Z7694 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5458,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6082,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3538,Z6852,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7086,(R u65 Z70 65)⟩,⟨(R u20 Z1010 20),Z5001,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1829,(R Z5610 u100 100),Z1829,Z1829⟩,⟨Z2772,Z6378,Z2772,Z2772⟩⟩,⟨⟨Z340,Z4334,(R (R Z7406 u16 16) u80 80),Z340⟩,⟨(R u20 Z1207 20),(R (R Z5140 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2133,Z5733,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,(R Z4739 u72 72),Z7525,Z518⟩,⟨Z1406,Z5264,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5968,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R (R Z6780 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4867 u72 72) u100 100),(R Z7749 u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5480,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6132,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,Z6887,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,Z7131,(R u65 Z129 65)⟩,⟨Z1108,Z5028,Z1108,Z1108⟩,⟨Z1924,Z5639,Z1924,Z1924⟩,⟨Z2817,Z6432,Z2817,Z2817⟩⟩,⟨⟨Z369,Z4455,(R (R Z7428 u16 16) u80 80),Z369⟩,⟨(R (R Z1248 u72 72) u84 84),Z5164,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2185 u108 108),(R (R (R Z5764 u39 39) u100 100) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4767 u72 72),(R Z7582 u92 92),Z555⟩,⟨(R u20 Z1430 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2334 45),Z5998,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,Z6806,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4906,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5513 u39 39) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2551 113),(R Z6206 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z6994 u108 108),(R u65 Z22 65)⟩,⟨Z962,(R (R Z4958 u39 39) u103 103),Z962,Z962⟩,⟨Z1737,Z5553,Z1737,Z1737⟩,⟨(R u113 Z2604 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4095,(R Z7238 u92 92),Z244⟩,⟨Z1147,Z5069,Z1147,Z1147⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨Z2850,Z6488,Z2850,Z2850⟩⟩,⟨⟨Z472,(R (R (R Z4560 u39 39) u100 100) u103 103),(R (R Z7455 u16 16) u80 80),Z472⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R Z2237 u108 108),Z5807,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R Z6724 u108 108),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4818 u39 39) u72 72) u103 103),Z7646,(R Z586 u16 16)⟩,⟨(R u93 Z1498 93),Z5437,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6056,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,Z6839,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R (R (R Z7071 u16 16) u80 80) u92 92),(R u1 Z41 1)⟩,⟨(R u20 Z998 20),(R (R Z4983 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5580,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z4207,(R Z7321 u92 92),Z291⟩,⟨Z1193,(R (R Z5119 u39 39) u103 103),Z1193,Z1193⟩,⟨(R Z2055 u39 39),(R Z5713 u100 100),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,Z6534,Z2878,Z2878⟩⟩,⟨⟨Z501,Z4655,(R (R Z7484 u16 16) u80 80),Z501⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨(R Z2266 u60 60),Z5849,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6748,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4844 u72 72),(R (R Z7712 u92 92) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5464 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6092,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z6857,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7101,(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z5007,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R Z5616 u100 100),Z1833,Z1833⟩,⟨(R Z2781 u126 126),Z6404,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4350,(R (R Z7414 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 Z1212 20),Z5144,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨Z2946,(R Z6574 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z539,(R Z4745 u72 72),Z7533,Z539⟩,⟨(R Z1410 u92 92),(R Z5271 u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R (R Z6784 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z746 u16 16),(R Z4875 u72 72),(R Z7769 u108 108),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6144 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,Z6893,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3991 u72 72),(R Z7145 u108 108),(R u20 Z158 20)⟩,⟨Z1117,(R (R Z5035 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1940,Z5649,Z1940,Z1940⟩,⟨Z2828,Z6444,Z2828,Z2828⟩⟩,⟨⟨Z376,Z4491,(R (R (R Z7434 u16 16) u80 80) u92 92),Z376⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5171 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2189,(R Z5773 u100 100),Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z6654,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z559,(R Z4772 u72 72),Z7600,Z559⟩,⟨(R u29 Z1477 29),Z5297,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6008,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,Z6813,Z3433,Z3433⟩⟩,⟨⟨Z883,Z4912,Z883,Z883⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5526,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2555 113),Z6220,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R (R Z6944 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,(R Z7017 u108 108),(R u65 Z26 65)⟩,⟨(R Z984 u84 84),Z4965,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z5560 u39 39) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2614 113),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z258,Z4123,(R Z7243 u92 92),Z258⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨Z1975,(R (R Z5686 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u64 Z2854 64),(R Z6500 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z483,(R (R Z4591 u39 39) u103 103),(R (R Z7462 u16 16) u80 80),Z483⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨Z2241,(R (R Z5819 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6734,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4826 u72 72),Z7654,(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z6064,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3512,Z6843,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),Z4991,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u62 Z2748 62),Z6349,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4223 u39 39) u103 103),(R Z7370 u108 108),(R Z295 u72 72)⟩,⟨Z1198,Z5126,Z1198,Z1198⟩,⟨(R (R Z2080 u72 72) u103 103),Z5721,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2887 u128 128),(R Z6542 u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z505,Z4707,Z7496,Z505⟩,⟨Z1380,Z5253,Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z5865,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6761,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4854 u72 72),(R Z7723 u92 92),(R Z694 u16 16)⟩,⟨Z1553,(R Z5468 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R Z6866 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R Z7111 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z5014 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z5627 u39 39) u103 103),Z1837,Z1837⟩,⟨(R Z2785 u126 126),Z6412,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z354,Z4367,(R (R Z7418 u16 16) u80 80),Z354⟩,⟨Z1217,(R Z5150 u100 100),Z1217,Z1217⟩,⟨Z2161,Z5749,Z2161,Z2161⟩,⟨(R u124 Z2976 124),Z6584,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z544,(R Z4751 u72 72),(R Z7549 u108 108),Z544⟩,⟨(R u20 Z1415 20),Z5279,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2324 109),Z5982,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R (R Z6788 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4879 u39 39) u72 72) u103 103),Z7791,(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z5490,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z6910 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7173 u16 16) u80 80),Z163⟩,⟨Z1121,Z5043,Z1121,Z1121⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨(R Z2836 u103 103),Z6456,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,(R Z4516 u100 100),(R (R (R Z7438 u16 16) u80 80) u92 92),Z406⟩,⟨(R u29 Z1261 29),Z5177,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,(R Z5782 u100 100),Z2199,Z2199⟩,⟨(R u124 Z3034 124),Z6668,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,(R Z4783 u72 72),(R Z7613 u108 108),Z563⟩,⟨(R u93 Z1486 93),Z5303,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6020,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,Z6820,Z3454,Z3454⟩⟩,⟨⟨Z927,Z4917,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z6250 u92 92),Z2574,Z2574⟩,⟨Z3674,Z6955,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,Z6974,(R u1 Z6 1)⟩,⟨(R Z933 u84 84),(R Z4927 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6276,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z4051,(R (R Z7190 u16 16) u80 80),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1137,Z5058,Z1137,Z1137⟩,⟨Z1957,(R Z5666 u100 100),Z1957,Z1957⟩,⟨Z2841,Z6470,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R (R Z7444 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5186,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2213,(R (R Z5792 u39 39) u103 103),Z2213,Z2213⟩,⟨Z3051,(R (R Z6716 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z573,(R (R (R Z4805 u39 39) u72 72) u103 103),Z7624,Z573⟩,⟨(R u93 Z1491 93),Z5425,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨Z3462,Z6826,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7057 u92 92),(R u65 Z34 65)⟩,⟨(R u20 Z991 20),Z4972,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1786 u39 39),Z5567,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2649 u60 60),(R (R Z6320 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z267,(R (R Z4159 u39 39) u103 103),(R (R (R Z7296 u16 16) u80 80) u92 92),Z267⟩,⟨Z1171,Z5104,Z1171,Z1171⟩,⟨Z2044,Z5694,Z2044,Z2044⟩,⟨(R u64 Z2860 64),(R Z6510 u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z492,(R (R Z4623 u39 39) u103 103),(R (R (R Z7470 u16 16) u80 80) u108 108),Z492⟩,⟨Z1353,Z5234,Z1353,Z1353⟩,⟨Z2249,(R (R Z5828 u39 39) u103 103),Z2249,Z2249⟩,⟨(R Z3258 u128 128),Z6739,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4831 u72 72),(R Z7670 u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5455,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2457 u16 16),(R Z6076 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,(R Z6849 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R (R Z7080 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z1007 20),Z4996,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨Z2763,Z6362,Z2763,Z2763⟩⟩,⟨⟨Z303,Z4314,(R (R Z7403 u16 16) u80 80),Z303⟩,⟨Z1203,Z5133,Z1203,Z1203⟩,⟨(R u109 Z2116 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u128 128),Z6552,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z510,(R Z4736 u72 72),(R Z7519 u92 92),Z510⟩,⟨Z1385,(R (R Z5260 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z5962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z6774,Z3321,Z3321⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4861 u72 72) u100 100),(R Z7741 u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6126 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,Z6875,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7128,(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5021 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5634,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2809,Z6426,Z2809,Z2809⟩⟩,⟨⟨Z363,(R Z4431 u100 100),(R (R Z7425 u16 16) u80 80),Z363⟩,⟨Z1231,Z5159,Z1231,Z1231⟩,⟨Z2182,(R Z5760 u100 100),Z2182,Z2182⟩,⟨Z2992,(R Z6604 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z550,(R Z4761 u72 72),(R Z7567 u92 92),Z550⟩,⟨(R u20 Z1424 20),(R (R Z5286 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2331 45),Z5992,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,Z6800,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4894 u72 72),(R Z7823 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z6192 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z6987 u92 92),(R u65 Z19 65)⟩,⟨(R u20 Z942 20),Z4953,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1734,(R Z5547 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4079,(R (R Z7197 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1144,Z5064,Z1144,Z1144⟩,⟨Z1966,Z5674,Z1966,Z1966⟩,⟨Z2846,Z6478,Z2846,Z2846⟩⟩,⟨⟨Z465,(R Z4555 u100 100),(R (R Z7451 u16 16) u80 80),Z465⟩,⟨Z1310,Z5213,Z1310,Z1310⟩,⟨Z2232,Z5802,Z2232,Z2232⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),Z6721,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z580,(R Z4812 u72 72),(R Z7637 u92 92),Z580⟩,⟨(R u93 Z1495 93),(R Z5433 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6050,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3467,(R Z6833 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7068 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u20 Z995 20),Z4980,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1791 u39 39),Z5573,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z4172,(R (R Z7302 u16 16) u80 80),Z282⟩,⟨Z1180,Z5111,Z1180,Z1180⟩,⟨Z2049,Z5704,Z2049,Z2049⟩,⟨Z2872,(R Z6520 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z498,(R (R Z4647 u39 39) u103 103),(R (R Z7477 u16 16) u80 80),Z498⟩,⟨(R Z1357 u92 92),Z5242,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2257,Z5839,Z2257,Z2257⟩,⟨Z3263,Z6743,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4839 u72 72) u100 100),(R Z7700 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6084,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3540,Z6853,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7088 u108 108),(R u65 Z71 65)⟩,⟨(R u20 Z1011 20),(R (R Z5004 u39 39) u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1830,(R Z5611 u100 100),Z1830,Z1830⟩,⟨Z2773,Z6382,Z2773,Z2773⟩⟩,⟨⟨Z343,Z4336,(R (R Z7409 u16 16) u80 80),Z343⟩,⟨(R u20 Z1208 20),Z5141,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2136,Z5734,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,(R (R Z4741 u72 72) u100 100),Z7526,Z519⟩,⟨(R Z1407 u92 92),Z5267,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R (R Z6781 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z722,(R (R (R Z4868 u39 39) u72 72) u103 103),(R Z7751 u108 108),Z722⟩,⟨(R u29 Z1568 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6136,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7137,(R u65 Z130 65)⟩,⟨Z1111,(R (R Z5030 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1930,Z5642,Z1930,Z1930⟩,⟨Z2818,Z6434,Z2818,Z2818⟩⟩,⟨⟨Z372,Z4467,(R (R Z7429 u16 16) u80 80),Z372⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5166 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2186 u108 108),(R (R (R Z5767 u39 39) u100 100) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6630 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,(R Z4769 u72 72),(R Z7583 u92 92),Z556⟩,⟨(R u29 Z1470 29),Z5292,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6002 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3397,(R Z6807 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4907,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5516,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R (R Z6940 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,Z6995,(R u65 Z23 65)⟩,⟨Z979,Z4959,Z979,Z979⟩,⟨Z1755,Z5555,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4099,(R Z7239 u92 92),Z247⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨Z1972,(R (R Z5681 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u64 Z2851 64),(R Z6494 u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z475,(R Z4587 u100 100),(R (R Z7456 u16 16) u80 80),Z475⟩,⟨Z1322,Z5218,Z1322,Z1322⟩,⟨(R Z2238 u108 108),Z5810,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6725,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4821 u72 72),Z7647,(R Z587 u16 16)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R Z6058 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3508,Z6840,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z7072 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z999 20),Z4986,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1817 u103 103),Z5583,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z6336 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z292,Z4211,(R (R Z7346 u92 92) u108 108),Z292⟩,⟨Z1195,Z5121,Z1195,Z1195⟩,⟨Z2070,(R Z5716 u100 100),Z2070,Z2070⟩,⟨Z2879,Z6536,Z2879,Z2879⟩⟩,⟨⟨Z502,Z4671,(R (R Z7486 u16 16) u80 80),Z502⟩,⟨Z1369,(R Z5248 u100 100),Z1369,Z1369⟩,⟨(R Z2267 u60 60),Z5853,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 Z3272 64),(R (R Z6749 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4848 u72 72),(R (R Z7713 u92 92) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6094,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,Z6858,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7107 u92 92),(R u1 Z101 1)⟩,⟨Z1065,Z5008,Z1065,Z1065⟩,⟨Z1834,(R (R Z5617 u39 39) u103 103),Z1834,Z1834⟩,⟨(R Z2782 u126 126),(R Z6406 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4351,(R (R Z7415 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u20 Z1213 20),Z5147,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2157,Z5742,Z2157,Z2157⟩,⟨(R u62 Z2952 62),(R Z6576 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z541,(R Z4746 u72 72),Z7534,Z541⟩,⟨(R Z1411 u92 92),(R Z5273 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),Z5977,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R (R Z6785 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4876 u39 39) u72 72) u103 103),Z7770,(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6146,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,(R Z6894 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,(R Z3992 u72 72),Z7146,Z159⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨Z2831,(R Z6450 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z377 u16 16),Z4493,(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z377 u16 16)⟩,⟨Z1254,Z5172,Z1254,Z1254⟩,⟨Z2196,(R Z5775 u100 100),Z2196,Z2196⟩,⟨(R u124 Z3030 124),Z6656,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,(R Z4773 u72 72),Z7602,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z5298,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6012,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3434,Z6815,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4913 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5527,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2556 113),Z6244,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3652,Z6946,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7038 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z4966,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z5561 u39 39) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2615 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z259,Z4131,(R Z7265 u108 108),Z259⟩,⟨Z1161,(R (R Z5094 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1976,Z5688,Z1976,Z1976⟩,⟨(R u64 Z2855 64),(R Z6502 u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z486,Z4595,(R (R Z7463 u16 16) u80 80),Z486⟩,⟨Z1333,(R (R Z5227 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2243,(R (R Z5822 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6735,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z593,(R Z4827 u72 72),Z7655,Z593⟩,⟨(R u29 Z1503 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z6066,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3521,Z6844,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R Z7076 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1003 20),(R Z4992 u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u62 Z2749 62),Z6350,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z296 u72 72),Z4227,(R (R Z7398 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1199,Z5127,Z1199,Z1199⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5724,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R Z2888 u128 128),(R Z6544 u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z506,Z4708,Z7498,Z506⟩,⟨Z1381,Z5254,Z1381,Z1381⟩,⟨(R u45 Z2302 45),Z5954,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z6764 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4855 u72 72),(R Z7724 u92 92),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5469 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z6869,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7112,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z5015 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z5628 u39 39) u103 103),Z1838,Z1838⟩,⟨(R Z2786 u126 126),Z6416,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z356,Z4368,(R (R Z7419 u16 16) u80 80),Z356⟩,⟨(R u20 Z1218 20),(R Z5152 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2170,(R (R (R Z5753 u39 39) u100 100) u103 103),Z2170,Z2170⟩,⟨Z2982,Z6588,Z2982,Z2982⟩⟩,⟨⟨Z545,(R Z4755 u72 72),Z7552,Z545⟩,⟨Z1416,Z5280,Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z5984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,(R (R Z6789 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4882 u39 39) u72 72) u103 103),(R Z7797 u108 108),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),Z5493,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6156,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R (R Z6917 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z7177 u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1122,Z5046,Z1122,Z1122⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R Z2837 u103 103),Z6458,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4519,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5178,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z5785 u100 100),Z2209,Z2209⟩,⟨(R u124 Z3035 124),Z6680,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,(R Z4799 u72 72),(R Z7615 u108 108),Z564⟩,⟨(R u93 Z1487 93),Z5306,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6022,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3455,Z6821,Z3455,Z3455⟩⟩,⟨⟨Z929,Z4920,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5534 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z6252 u92 92),Z2575,Z2575⟩,⟨Z3675,Z6956,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z6975 u108 108),(R u1 Z8 1)⟩,⟨Z934,(R (R Z4929 u39 39) u103 103),Z934,Z934⟩,⟨Z1712,(R (R (R Z5543 u39 39) u100 100) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6280,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z4055,(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1140,Z5059,Z1140,Z1140⟩,⟨Z1962,(R Z5668 u100 100),Z1962,Z1962⟩,⟨(R u64 Z2842 64),Z6472,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z455,Z4536,(R (R (R Z7446 u16 16) u80 80) u108 108),Z455⟩,⟨Z1304,Z5208,Z1304,Z1304⟩,⟨Z2215,(R (R Z5795 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u124 Z3080 124),Z6717,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z574,(R Z4806 u72 72),(R Z7633 u92 92),Z574⟩,⟨(R u93 Z1492 93),Z5426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R Z6829 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7059,Z35⟩,⟨(R u20 Z992 20),Z4973,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1787 u39 39),Z5568,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2659 124),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z269,Z4163,(R (R Z7298 u16 16) u80 80),Z269⟩,⟨Z1172,(R (R Z5107 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2045,Z5697,Z2045,Z2045⟩,⟨Z2867,(R Z6512 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z495,(R (R Z4627 u39 39) u103 103),(R (R (R Z7471 u16 16) u80 80) u108 108),Z495⟩,⟨(R Z1354 u92 92),(R Z5237 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2251,(R (R Z5831 u39 39) u103 103),Z2251,Z2251⟩,⟨(R Z3259 u128 128),Z6740,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4834 u72 72),(R Z7688 u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6078,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3533,Z6850,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,Z7082,(R u65 Z68 65)⟩,⟨(R u20 Z1008 20),Z4997,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1827,Z5604,Z1827,Z1827⟩,⟨Z2764,Z6366,Z2764,Z2764⟩⟩,⟨⟨Z308,Z4316,(R (R (R Z7404 u16 16) u80 80) u108 108),Z308⟩,⟨Z1204,Z5137,Z1204,Z1204⟩,⟨(R u109 Z2121 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,(R Z4737 u72 72),Z7522,Z511⟩,⟨Z1386,Z5261,Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z5964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,Z6776,Z3324,Z3324⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4863 u72 72) u100 100),Z7742,(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6128 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,Z6878,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,Z7129,(R u65 Z127 65)⟩,⟨Z1098,Z5022,Z1098,Z1098⟩,⟨(R u109 Z1917 109),Z5637,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2810 u39 39),Z6428,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z365,(R (R Z4439 u39 39) u103 103),(R (R Z7426 u16 16) u80 80),Z365⟩,⟨Z1236,Z5160,Z1236,Z1236⟩,⟨(R Z2183 u108 108),(R (R (R Z5762 u39 39) u100 100) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2997 u126 126),Z6606,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,(R Z4763 u72 72),Z7572,Z551⟩,⟨Z1425,(R (R Z5287 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5994,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3392,Z6801,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4897 u72 72),(R Z7824 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),Z5502,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2549 113),Z6198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R (R Z6937 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z6989 u92 92),(R u65 Z20 65)⟩,⟨(R u20 Z943 20),Z4955,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1735,(R Z5550 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R (R Z6297 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4083 u100 100),(R (R Z7198 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1145,(R (R Z5065 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨(R u64 Z2848 64),Z6480,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z466,(R Z4556 u100 100),(R (R Z7453 u16 16) u80 80),Z466⟩,⟨Z1316,(R (R Z5214 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2235,Z5803,Z2235,Z2235⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6722,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z581,(R Z4815 u72 72),Z7643,Z581⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6052,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R Z6834 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7069 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R Z4981 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5576,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z4175,(R (R Z7303 u16 16) u80 80),Z283⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨Z2050,(R (R (R Z5709 u39 39) u100 100) u103 103),Z2050,Z2050⟩,⟨Z2873,(R Z6524 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z499,(R (R Z4648 u39 39) u103 103),(R (R Z7479 u16 16) u80 80),Z499⟩,⟨(R Z1359 u92 92),Z5243,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2260,Z5842,Z2260,Z2260⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6744,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4840 u72 72),(R Z7702 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5460,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6086,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3542,Z6854,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7095,Z88⟩,⟨Z1042,Z5005,Z1042,Z1042⟩,⟨Z1831,(R Z5612 u100 100),Z1831,Z1831⟩,⟨Z2776,Z6386,Z2776,Z2776⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4338 u39 39) u103 103),(R (R Z7411 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1209,Z5142,Z1209,Z1209⟩,⟨Z2150,Z5737,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6570,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,(R (R (R Z4743 u39 39) u72 72) u103 103),Z7528,Z522⟩,⟨(R Z1408 u92 92),(R (R (R Z5269 u39 39) u100 100) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z724,(R Z4871 u72 72),Z7760,Z724⟩,⟨(R u29 Z1569 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6138,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z6891,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R Z7138 u108 108),Z139⟩,⟨Z1114,(R (R Z5031 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1936,Z5643,Z1936,Z1936⟩,⟨Z2820,Z6436,Z2820,Z2820⟩⟩,⟨⟨(R Z374 u16 16),(R Z4475 u100 100),(R (R Z7431 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R Z1251 u72 72),(R (R Z5167 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2187,(R Z5768 u100 100),Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R Z6632 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z557,(R Z4770 u72 72),Z7592,Z557⟩,⟨(R u29 Z1473 29),Z5293,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z6004 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4909,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5521,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,(R (R Z6941 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7002 u108 108),(R u65 Z24 65)⟩,⟨Z980,Z4960,Z980,Z980⟩,⟨Z1756,Z5558,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z4117,(R (R Z7241 u92 92) u108 108),Z249⟩,⟨Z1154,Z5091,Z1154,Z1154⟩,⟨Z1973,(R (R Z5682 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2852,(R Z6496 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z476,(R Z4588 u100 100),(R (R Z7459 u16 16) u80 80),Z476⟩,⟨Z1328,Z5221,Z1328,Z1328⟩,⟨(R Z2239 u108 108),Z5813,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6732,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4822 u72 72),Z7649,(R Z588 u16 16)⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z6060 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3509,(R Z6841 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z7073 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z1000 20),Z4987,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨Z2734,(R (R Z6342 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z293,(R Z4215 u100 100),(R Z7348 u92 92),Z293⟩,⟨Z1196,Z5122,Z1196,Z1196⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5717 u39 39) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2882,Z6538,Z2882,Z2882⟩⟩,⟨⟨Z503,Z4691,(R Z7490 u92 92),Z503⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨(R Z2268 u60 60),Z5856,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u64 Z3274 64),Z6756,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z671,(R (R (R Z4851 u39 39) u72 72) u103 103),(R (R Z7715 u92 92) u108 108),Z671⟩,⟨(R u93 Z1534 93),(R Z5466 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6108,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3570,(R Z6863 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3856,Z7108,(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5011,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5621,Z1835,Z1835⟩,⟨Z2783,(R Z6408 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4352,(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1214 20),(R Z5148 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2158,Z5743,Z2158,Z2158⟩,⟨(R u62 Z2965 62),Z6578,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,(R Z4747 u72 72),Z7536,Z542⟩,⟨Z1412,(R Z5276 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z5978,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4877 u39 39) u72 72) u103 103),(R Z7776 u108 108),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5488,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6148,Z2522,Z2522⟩,⟨Z3617,(R (R Z6902 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4007 u72 72),(R Z7152 u108 108),(R u20 Z160 20)⟩,⟨Z1119,Z5038,Z1119,Z1119⟩,⟨Z1945,(R (R Z5655 u39 39) u103 103),Z1945,Z1945⟩,⟨(R Z2834 u103 103),(R Z6452 u92 92),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z378 u16 16),Z4511,(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z5778 u100 100),Z2197,Z2197⟩,⟨(R u124 Z3031 124),Z6660,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z561,(R (R (R Z4776 u39 39) u72 72) u103 103),Z7607,Z561⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R Z6818 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z908,Z4915,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6246,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R Z6948 u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7041,(R u65 Z28 65)⟩,⟨(R Z986 u84 84),Z4967,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5562 u39 39) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2616 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z4132,(R Z7275 u108 108),Z261⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨Z2030,Z5689,Z2030,Z2030⟩,⟨Z2856,(R Z6504 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z488,Z4597,(R (R Z7466 u16 16) u80 80),Z488⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨Z2244,(R (R Z5823 u39 39) u103 103),Z2244,Z2244⟩,⟨Z3211,Z6736,Z3211,Z3211⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4828 u72 72) u100 100),Z7657,(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5448,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨Z3527,Z6845,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R (R Z7077 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1004 20),Z4993,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1823,Z5599,Z1823,Z1823⟩,⟨(R u62 Z2752 62),Z6354,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z297 u72 72),Z4231,(R (R Z7399 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1200,Z5129,Z1200,Z1200⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5725 u39 39) u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2889,Z6546,Z2889,Z2889⟩⟩,⟨⟨Z507,Z4719,(R Z7501 u92 92),Z507⟩,⟨Z1382,Z5257,Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3284 64),(R Z6768 u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z696,(R Z4858 u72 72),Z7733,Z696⟩,⟨(R u29 Z1555 29),(R Z5472 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6120,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3577,Z6870,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,Z7113,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z5016 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R (R Z5631 u39 39) u103 103),Z1840,Z1840⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨Z357,Z4402,(R (R Z7421 u16 16) u80 80),Z357⟩,⟨(R u20 Z1220 20),(R Z5153 u100 100),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2171,(R Z5754 u100 100),Z2171,Z2171⟩,⟨(R u124 Z2986 124),Z6592,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,(R Z4757 u72 72),Z7554,Z546⟩,⟨(R u20 Z1418 20),Z5281,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2326 109),(R Z5986 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R (R Z6791 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R Z4884 u72 72),(R Z7798 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6184,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,(R (R Z6932 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4023 u72 72),Z7180,(R (R Z189 u72 72) u100 100)⟩,⟨Z1133,Z5047,Z1133,Z1133⟩,⟨Z1951,Z5659,Z1951,Z1951⟩,⟨(R Z2838 u103 103),Z6460,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4523 u39 39) u103 103),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5179,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,(R (R Z5789 u39 39) u103 103),Z2210,Z2210⟩,⟨Z3038,Z6692,Z3038,Z3038⟩⟩,⟨⟨Z565,(R Z4800 u72 72),Z7618,Z565⟩,⟨(R u93 Z1488 93),Z5309,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6024,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,(R Z6822 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z930 u84 84),Z4922,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5535,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6256,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3689,Z6957,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z6976,(R u1 Z9 1)⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨Z1723,(R Z5544 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6284,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4071,(R (R Z7193 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨Z1963,(R Z5671 u100 100),Z1963,Z1963⟩,⟨Z2843,Z6474,Z2843,Z2843⟩⟩,⟨⟨Z459,Z4539,(R (R Z7447 u16 16) u80 80),Z459⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2229,Z5797,Z2229,Z2229⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6718,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z575,(R Z4808 u72 72),(R Z7634 u92 92),Z575⟩,⟨(R u93 Z1493 93),Z5427,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,(R Z6831 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7061 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z993 20),Z4974,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1788 u39 39),Z5571,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2665 124),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z270,Z4167,(R (R Z7299 u16 16) u80 80),Z270⟩,⟨Z1173,Z5109,Z1173,Z1173⟩,⟨Z2046,Z5698,Z2046,Z2046⟩,⟨Z2869,(R Z6516 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z496,(R (R Z4631 u39 39) u103 103),(R (R (R Z7472 u16 16) u80 80) u108 108),Z496⟩,⟨(R Z1355 u92 92),(R (R Z5239 u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2253,(R (R Z5834 u39 39) u103 103),Z2253,Z2253⟩,⟨(R Z3260 u128 128),(R Z6741 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4837 u72 72),(R Z7692 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5457,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6080,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3536,Z6851,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7084 u92 92),(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),Z4998,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1828,Z1828⟩,⟨Z2770,Z6368,Z2770,Z2770⟩⟩,⟨⟨(R Z323 u39 39),Z4327,(R (R Z7405 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u20 Z1206 20),Z5139,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2122 109),Z5732,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4738 u72 72),(R Z7524 u108 108),Z512⟩,⟨Z1402,Z5263,Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z5966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R (R Z6779 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4864 u72 72) u100 100),(R Z7748 u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z5477,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6130,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,(R (R Z6886 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R Z7130 u108 108),(R u65 Z128 65)⟩,⟨Z1107,Z5025,Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z5638,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2815,Z6430,Z2815,Z2815⟩⟩,⟨⟨Z366,Z4451,(R (R (R Z7427 u16 16) u80 80) u108 108),Z366⟩,⟨Z1242,Z5161,Z1242,Z1242⟩,⟨(R Z2184 u108 108),(R (R (R Z5763 u39 39) u100 100) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z6610,Z2999,Z2999⟩⟩,⟨⟨Z554,(R Z4764 u72 72),(R Z7580 u92 92),Z554⟩,⟨(R u20 Z1427 20),(R (R Z5288 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2333 45),Z5996,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3393,Z6803,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5505,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z6200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,(R (R Z6938 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z6992,(R u65 Z21 65)⟩,⟨(R u20 Z944 20),(R Z4956 u100 100),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1736,(R (R Z5551 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4091 u39 39) u103 103),(R (R Z7200 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1146,Z5068,Z1146,Z1146⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨(R u64 Z2849 64),Z6484,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z471,(R (R (R Z4559 u39 39) u100 100) u103 103),(R (R (R Z7454 u16 16) u80 80) u108 108),Z471⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨(R Z2236 u108 108),Z5806,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z6723,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z585,(R Z4817 u72 72),(R Z7645 u108 108),Z585⟩,⟨(R u93 Z1497 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6054,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3496,(R Z6836 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z7070 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z997 20),Z4982,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5577,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z4203,(R (R Z7305 u16 16) u80 80),Z290⟩,⟨Z1184,(R Z5117 u100 100),Z1184,Z1184⟩,⟨(R Z2053 u39 39),(R Z5712 u100 100),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2876,(R Z6528 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z500,Z4651,(R (R Z7481 u16 16) u80 80),Z500⟩,⟨Z1362,Z5246,Z1362,Z1362⟩,⟨(R Z2263 u60 60),Z5846,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6745,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z7707 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5463,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6090,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3563,(R Z6856 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R Z7096 u92 92),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5006,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5613 u100 100),Z1832,Z1832⟩,⟨Z2779,Z6402,Z2779,Z2779⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4340 u39 39) u103 103),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨Z1211,Z5143,Z1211,Z1211⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨Z2942,Z6572,Z2942,Z2942⟩⟩,⟨⟨Z531,(R Z4744 u72 72),(R Z7532 u108 108),Z531⟩,⟨(R Z1409 u92 92),(R Z5270 u100 100),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R (R Z6783 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z745 u16 16),(R Z4872 u72 72),Z7763,(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6140,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,Z6892,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7139,Z141⟩,⟨Z1116,(R (R Z5032 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1937,Z5646,Z1937,Z1937⟩,⟨Z2822,Z6440,Z2822,Z2822⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4483 u39 39) u103 103),(R (R Z7432 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5168 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2188 u108 108),(R Z5770 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6644 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z558,(R Z4771 u72 72),Z7594,Z558⟩,⟨(R u29 Z1474 29),Z5294,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6006,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3432,Z6812,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4911 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5524 u39 39) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),Z6216,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,(R (R Z6943 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7016 u108 108),(R u65 Z25 65)⟩,⟨(R Z983 u84 84),Z4961,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1757,(R (R Z5559 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2613 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z250,Z4119,(R Z7242 u92 92),Z250⟩,⟨Z1155,(R Z5092 u100 100),Z1155,Z1155⟩,⟨Z1974,(R (R Z5683 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2853,(R Z6498 u92 92),Z2853,Z2853⟩⟩,⟨⟨Z478,(R (R Z4589 u39 39) u103 103),(R (R (R Z7461 u16 16) u80 80) u108 108),Z478⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R Z2240 u108 108),(R (R Z5818 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4825 u72 72),(R Z7653 u108 108),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),Z5442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6062,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3510,Z6842,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7074 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z1001 20),Z4990,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1820,Z5589,Z1820,Z1820⟩,⟨(R u62 Z2743 62),(R (R Z6344 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4219,Z7357,(R Z294 u72 72)⟩,⟨Z1197,Z5123,Z1197,Z1197⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5718,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2885,Z6540,Z2885,Z2885⟩⟩,⟨⟨Z504,Z4706,Z7495,Z504⟩,⟨Z1374,(R (R Z5250 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z5859,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6759,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4852 u72 72),(R Z7718 u92 92),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R Z5467 u100 100),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2494 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3572,(R Z6864 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,Z7110,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5013 u39 39) u100 100) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R (R Z5626 u39 39) u103 103),Z1836,Z1836⟩,⟨(R Z2784 u126 126),Z6410,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4356,(R (R Z7417 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1215,(R (R (R Z5149 u39 39) u100 100) u103 103),Z1215,Z1215⟩,⟨Z2159,Z5746,Z2159,Z2159⟩,⟨(R u124 Z2975 124),Z6580,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z543,(R Z4750 u72 72),(R Z7547 u108 108),Z543⟩,⟨Z1414,(R (R Z5277 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5980,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R (R Z6787 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z750,(R (R (R Z4878 u39 39) u72 72) u103 103),Z7788,Z750⟩,⟨(R u93 Z1590 93),Z5489,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6152,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,(R Z6906 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4016 u72 72),(R Z7154 u108 108),(R u20 Z161 20)⟩,⟨Z1120,Z5041,Z1120,Z1120⟩,⟨Z1946,Z5656,Z1946,Z1946⟩,⟨Z2835,Z6454,Z2835,Z2835⟩⟩,⟨⟨(R Z379 u16 16),(R Z4515 u100 100),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R Z379 u16 16)⟩,⟨(R u29 Z1260 29),Z5174,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2198,(R Z5779 u100 100),Z2198,Z2198⟩,⟨(R u124 Z3032 124),Z6664,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z562,(R Z4779 u72 72),Z7609,Z562⟩,⟨(R u93 Z1485 93),Z5302,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z6819,Z3452,Z3452⟩⟩,⟨⟨Z926,Z4916,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6248,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,Z6953,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z7053 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z988,Z4968,Z988,Z988⟩,⟨(R Z1762 u100 100),(R (R Z5565 u39 39) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,(R Z4151 u100 100),Z7284,Z262⟩,⟨Z1169,Z5098,Z1169,Z1169⟩,⟨Z2041,Z5692,Z2041,Z2041⟩,⟨(R u64 Z2857 64),(R (R Z6506 u92 92) u108 108),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z489,Z4603,(R (R (R Z7468 u16 16) u80 80) u108 108),Z489⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨Z2246,(R (R Z5824 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u64 Z3216 64),(R Z6737 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4829 u72 72),(R Z7667 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5449,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2441 64),Z6070,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3528,Z6846,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R (R Z7078 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1005 20),(R (R Z4994 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1824,(R (R Z5600 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u62 Z2754 62),(R Z6357 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z299 u72 72),Z4236,(R (R (R Z7400 u16 16) u80 80) u92 92),(R Z299 u72 72)⟩,⟨Z1201,(R (R Z5130 u39 39) u103 103),Z1201,Z1201⟩,⟨(R u45 Z2084 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u128 128),Z6548,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z508,(R Z4733 u72 72),(R Z7516 u92 92),Z508⟩,⟨Z1383,(R Z5258 u100 100),Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z5958,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,Z6771,Z3319,Z3319⟩⟩,⟨⟨Z714,(R (R Z4859 u72 72) u100 100),(R Z7734 u108 108),Z714⟩,⟨(R u29 Z1556 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6122,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z6871,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7122 u92 92),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R Z5017 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,Z5632,Z1871,Z1871⟩,⟨Z2791,Z6420,Z2791,Z2791⟩⟩,⟨⟨Z359,Z4404,(R (R (R Z7423 u16 16) u80 80) u92 92),Z359⟩,⟨Z1221,(R Z5156 u100 100),Z1221,Z1221⟩,⟨Z2179,(R Z5755 u100 100),Z2179,Z2179⟩,⟨(R u124 Z2987 124),Z6596,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,(R (R Z4758 u72 72) u100 100),Z7557,Z547⟩,⟨Z1419,Z5284,Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z5988 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,Z6793,Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),(R Z4885 u72 72),(R Z7800 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1594 93),Z5495,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6188,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R (R Z6933 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4031 u72 72),(R Z7181 u108 108),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1134,Z5050,Z1134,Z1134⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R Z2839 u103 103),Z6464,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4527,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5182,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R (R Z5790 u39 39) u103 103),Z2211,Z2211⟩,⟨Z3043,Z6713,Z3043,Z3043⟩⟩,⟨⟨Z567,(R Z4802 u72 72),Z7620,Z567⟩,⟨(R u93 Z1489 93),Z5420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6030,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩,⟨⟨(R Z931 u84 84),Z4923,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6260,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3690,(R Z6960 u92 92),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29584 ok29584)
