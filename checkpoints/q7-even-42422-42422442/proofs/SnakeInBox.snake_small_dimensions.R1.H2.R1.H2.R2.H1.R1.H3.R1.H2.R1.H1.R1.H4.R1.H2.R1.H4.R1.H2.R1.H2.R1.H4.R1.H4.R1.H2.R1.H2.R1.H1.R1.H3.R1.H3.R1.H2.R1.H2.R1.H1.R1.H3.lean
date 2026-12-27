import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698303697911824) (lf 57349) (lf 57349)) (node (lf 1450149) (lf 17046683700) (lf 1450149) (lf 1450149)) (node (lf 1098995421161226388) (lf 138004547862616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 9076843028238220197958) (lf 3293443) (lf 3293443))) (node (node (lf 13745036271623) (lf 85766202163224) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622125) (lf 85221278679048) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510338135) (lf 96766418878476) (lf 6510338135) (lf 6510338135)) (lf 3227975)) (node (node (lf 44531361898509) (lf 774704901304713244) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309039) (lf 1071941933398343700) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 7231871356900223533078) (lf 7047274535) (lf 7047274535)) (lf 878296495001272336)) (node (node (lf 48929945329673) (lf 95669054717996) (lf 48929945329673) (lf 48929945329673)) (node (lf 57730333745161) (lf 137999850078246) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657385143260479568) (lf 16509747288) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 95668450787374))) (node (node (node (lf 1597579) (lf 9371648630159615164432) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 109956263641152) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568553853078) (lf 1108016360619688046) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391763)) (node (node (lf 900799099506311300) (lf 11543085080) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557187603) (lf 1130494775330652172) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401457315920) (lf 91268994875406) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 114910844559501) (lf 1144000075715313692) (lf 114910844559501) (lf 114910844559501)) (node (lf 581699) (lf 1130538756467507222) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 135250937036836) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 94568939094040)) (node (node (lf 990878240020267148) (lf 954857684640301100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7181279307) (lf 1130531061630828592) (lf 7181279307) (lf 7181279307)) (node (lf 7852433461) (lf 1062939679261392932) (lf 7852433461) (lf 7852433461)) (lf 1335348))) (node (node (node (lf 10000343173) (lf 783705504295010320) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 1144024264971223112) (lf 130304812884109) (lf 130304812884109)) (node (lf 778267) (lf 114358336749576) (lf 778267) (lf 778267)) (lf 3162407)) (node (node (lf 95118293049483) (lf 117653515960344) (lf 95118293049483) (lf 95118293049483)) (node (lf 417835) (lf 1107970729880502284) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 1062927584633487374) (lf 1876131) (lf 1876131)) (lf 3506539)) (node (node (lf 29139004465171) (lf 94568603549726) (lf 29139004465171) (lf 29139004465171)) (node (lf 1630279) (lf 2056280) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 127555160834096) (lf 892973) (lf 892973)) (lf 89620667088924)) (node (node (lf 417827) (lf 1144009971319881774) (lf 417827) (lf 417827)) (node (lf 53331750363153) (lf 1071964473856475204) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105591) (lf 1153030368069730352) (lf 2105591) (lf 2105591)) (lf 117658683621440))) (node (node (node (lf 4764852231) (lf 1143993478645547024) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 139652339056726) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9224371956932425629850) (lf 7674737322161552801800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391803)) (node (node (lf 9961448974183116652550) (lf 117653516156952) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362575917) (lf 1044920335231418382) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1153055654958497812) (lf 7315693605) (lf 7315693605)) (lf 3441021)) (node (node (lf 30238650343447) (lf 86866519392286) (lf 30238650343447) (lf 30238650343447)) (node (lf 40136939708425) (lf 882795697320525860) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663206) (lf 13288276038) (lf 139654017663206) (lf 139654017663206)) (lf 10603749406)) (node (node (lf 10847144907794593103878) (lf 4295409716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 1044942872669519940) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 139651063988300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79169132363792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 123151745286198) (lf 15637717129) (lf 15637717129)) (node (lf 65426915254343) (lf 138005084799064) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 1044949469739286608) (lf 3547567) (lf 3547567))) (node (node (lf 9739988966106397196292) (lf 1008892084880637976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362477615) (lf 1071941932593037320) (lf 4362477615) (lf 4362477615)) (node (lf 6376054815) (lf 129751768203276) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 26939175837705) (lf 8264925057125391384604) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341871) (lf 738675561106538518) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 9076590800270807924758) (lf 7986798631) (lf 7986798631)) (lf 89619861782544)) (node (node (lf 237595) (lf 11543150636) (lf 237595) (lf 237595)) (node (lf 128107132035271) (lf 1107976778201088038) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 135255500439656) (lf 7986913395) (lf 7986913395)) (lf 900815593925050414))) (node (node (node (lf 1089541) (lf 711647910256951312) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 117653516156992) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106505241) (lf 1108019659154571380) (lf 48934106505241) (lf 48934106505241)) (lf 3473693)) (node (node (lf 13624254603) (lf 1144008871808172056) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 891797947766325260) (lf 64324987412501) (lf 64324987412501)) (node (lf 1153045214564942032) (lf 114358739402766) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795)) (node (node (lf 936845489248256136) (lf 10469605404) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1630403) (lf 11141341222) (lf 1630403) (lf 1630403)) (node (lf 1908937) (lf 108862791794726) (lf 1908937) (lf 1908937)) (lf 10939367448)) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 1130534360165761072) (lf 44535388872717) (lf 44535388872717)) (node (lf 134706416615636) (lf 1062940778773020710) (lf 134706416615636) (lf 134706416615636)) (lf 139648916504628))) (node (node (node (lf 11074117765) (lf 79168461504528) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 14227767372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810635) (lf 130851011411976) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 95118293049477) (lf 442392) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548443) (lf 698140415144149006) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 90169885884436) (lf 1892515) (lf 1892515)) (lf 3457393)) (node (node (lf 29139004465157) (lf 95668115193886) (lf 29139004465157) (lf 29139004465157)) (node (lf 12027736550504384708614) (lf 15838961772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906717924) (lf 135251742343216) (lf 15906717924) (lf 15906717924)) (lf 10940022812)) (node (node (lf 1466531) (lf 109962840309806) (lf 1466531) (lf 1466531)) (node (lf 123159329702032) (lf 1107993270875504708) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007273) (lf 1107982273275953200) (lf 2007273) (lf 2007273)) (lf 13423108168))) (node (node (node (lf 9597689991) (lf 7896107262643771342864) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 698139315229851656) (lf 131403519221927) (lf 131403519221927)) (node (lf 794717) (lf 8781541966586139164680) (lf 794717) (lf 794717)) (lf 3375425)) (node (node (lf 96217938927759) (lf 14362001432) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 1107970730014720014) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 108861718052886) (lf 15906709733) (lf 15906709733)) (lf 3359103)) (node (node (lf 47832447049751) (lf 900806791993557022) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745223) (lf 1044925283906158628) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017630382) (lf 135253218738246) (lf 139654017630382) (lf 139654017630382)) (lf 1144003926154002462)) (node (node (lf 15503515783) (lf 524340) (lf 15503515783) (lf 15503515783)) (node (lf 64327403610133) (lf 1130538759688732742) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310388927) (lf 8707908145663846449220) (lf 140204310388927) (lf 140204310388927)) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 1143993478645219344) (lf 1335429) (lf 1335429)) (node (lf 1908873) (lf 123151745384502) (lf 1908873) (lf 1908873)) (node (lf 103366625961301253300994070) (lf 1062977065811017832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326217) (lf 1108013059601662040) (lf 3326217) (lf 3326217))) (node (node (lf 9740205143287027277830) (lf 86866519113752) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288702993) (lf 140747891343368) (lf 3288702993) (lf 3288702993)) (node (lf 15101321375) (lf 936825694213242892) (lf 15101321375) (lf 15101321375)) (lf 3359063)) (node (node (lf 10035389090457605750796) (lf 10469408796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 17114325151) (lf 891797948437413910) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1153035863883120662) (lf 15638257831) (lf 15638257831)) (lf 9664225296)) (node (node (lf 1302683) (lf 1008900880973873196) (lf 1302683) (lf 1302683)) (node (lf 114912455598217) (lf 1130511270421233712) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 135255768875116) (lf 16577880275) (lf 16577880275)) (lf 107214061273134))) (node (node (node (lf 4630585349) (lf 7822131135164449013776) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 14362001472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53332287234073) (lf 81372987424776) (lf 53332287234073) (lf 53332287234073)) (lf 3408159)) (node (node (lf 42333143932939) (lf 95662612267032) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633258023) (lf 137998105247756) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589652176) (lf 130851414065166) (lf 140752589652176) (lf 140752589652176)) (lf 3260771)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 16845766704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091)) (lf 116559171977240)) (node (node (lf 122606218043535) (lf 7896161321232462676012) (lf 122606218043535) (lf 122606218043535)) (node (lf 100344827939109294114947084) (lf 891820488761327684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975031351) (lf 8560172052492199690288) (lf 69826975031351) (lf 69826975031351)) (lf 116559171977270))) (node (node (node (lf 13221798021) (lf 79169132609552) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 963886874261880908) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827019) (lf 7305703361494888349704) (lf 1827019) (lf 1827019)) (lf 3457325)) (node (node (lf 774704907479523466) (lf 524312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2056383) (lf 792718756098211854) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 114359142055956) (lf 1990819) (lf 1990819)) (lf 3211639)) (node (node (lf 85771907383428) (lf 86866519293982) (lf 85771907383428) (lf 85771907383428)) (node (lf 963880284776317062) (lf 16846323828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307833233580) (lf 13154058308) (lf 130307833233580) (lf 130307833233580)) (lf 1144003926019784732)) (node (node (lf 15369347237) (lf 1008901980485681198) (lf 15369347237) (lf 15369347237)) (node (lf 123159329702032) (lf 1130517868967493702) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056435) (lf 1153049059767681072) (lf 2056435) (lf 2056435)) (lf 1335372))) (node (node (node (lf 10134610055) (lf 1143993478645645328) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 1130493675550572552) (lf 131403384938639) (lf 131403384938639)) (node (lf 761933) (lf 1044909887320686600) (lf 761933) (lf 761933)) (lf 3506497)) (node (node (lf 711647915559436422) (lf 1144030862041055256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 499741) (lf 747682760227078164) (lf 499741) (lf 499741)) (node (lf 15906676901) (lf 129752439291926) (lf 15906676901) (lf 15906676901)) (lf 3506559)) (node (node (lf 963857191810515078) (lf 1008893184392658974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729796874309) (lf 1130537657895387172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976881) (lf 129756331606096) (lf 7449976881) (lf 7449976881)) (lf 94568939257900)) (node (node (lf 11208532105) (lf 109956263641140) (lf 11208532105) (lf 11208532105)) (node (lf 102762974726248130400632852) (lf 138002668650576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9408965512754617893054) (lf 1153052359644790852) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 702640710331105296) (lf 1335431) (lf 1335431)) (node (lf 7181017131) (lf 17046683702) (lf 7181017131) (lf 7181017131)) (node (lf 1108007568553951430) (lf 1130534364192292972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244303) (lf 1153052362060709992) (lf 3244303) (lf 3244303))) (node (node (lf 9731907717) (lf 783720896249823256) (lf 9731907717) (lf 9731907717)) (node (lf 11879702673) (lf 10403020812) (lf 11879702673) (lf 11879702673)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 114908697059469) (lf 85767007764508) (lf 114908697059469) (lf 114908697059469)) (node (lf 1441187619047702576) (lf 1044920335768289302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 96768029491236) (lf 16577781959) (lf 16577781959)) (lf 1144003925214478352)) (node (node (lf 10478164998020038606868) (lf 900814488574951468) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 936859236700815496) (lf 1130517867491098672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157)) (lf 10939269172))) (node (node (node (lf 2483200005) (lf 7379472327789397770256) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 1008922871206674496) (lf 103915728511117) (lf 103915728511117)) (node (lf 778333) (lf 8707538817509052563464) (lf 778333) (lf 778333)) (lf 3227941)) (node (node (lf 42334217805837) (lf 1144009971319816216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 1071941932861472780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 7231916388498450808846) (lf 1892581) (lf 1892581)) (lf 3260777)) (node (node (lf 14161436819) (lf 9371909845535072895004) (lf 14161436819) (lf 14161436819)) (node (lf 954873085387358340) (lf 16845946950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 107763951239216) (lf 893035) (lf 893035)) (lf 774708756574732316)) (node (node (lf 8191210140077751713934) (lf 1008901980485484590) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6510223437) (lf 138001863344196) (lf 6510223437) (lf 6510223437)) (node (lf 1144050111280365782) (lf 891809489148756016) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 1335360))) (node (node (node (lf 1543577607) (lf 900799095143661584) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 117661971955796) (lf 25841409253391) (lf 25841409253391)) (node (lf 2056403) (lf 882780299661443080) (lf 2056403) (lf 2056403)) (lf 3359031)) (node (node (lf 25839664226315) (lf 139646432968728) (lf 25839664226315) (lf 25839664226315)) (node (lf 2056347) (lf 1130512367651176462) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 130851816718356) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 10603642910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1646665) (lf 2097403) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 134153572876356) (lf 7449927727) (lf 7449927727)) (lf 89620801306654)) (node (node (lf 56628540203047) (lf 123156980039726) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430150867) (lf 1130531063107223622) (lf 14430150867) (lf 14430150867)) (node (lf 208914457788476) (lf 8707755023276515573828) (lf 208914457788476) (lf 208914457788476)) (lf 116561319460940))) (node (node (node (lf 13355901063) (lf 139647641436176) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1130511267736879112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101304989) (lf 8781695088973470040072) (lf 15101304989) (lf 15101304989)) (lf 3293509)) (node (node (lf 783713206178758790) (lf 711654506655629340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592311) (lf 1130511268542185492) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455)) (lf 734172510832263184)) (node (node (lf 963857191810515078) (lf 123155906297886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259970569) (lf 882796796832153638) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726417) (lf 17181573200) (lf 7315726417) (lf 7315726417)) (lf 107213927055404)) (node (node (lf 15637815463) (lf 139646433067060) (lf 15637815463) (lf 15637815463)) (node (lf 134704470204565) (lf 1098992668690514000) (lf 134704470204565) (lf 134704470204565)) (node (lf 3187075) (lf 1062958370959065158) (lf 3187075) (lf 3187075)) (lf 1144030866671910996))))) (node (node (node (node (node (lf 90119) (lf 783705503086870544) (lf 90119) (lf 90119)) (node (lf 11879620745) (lf 5100798006) (lf 11879620745) (lf 11879620745)) (node (lf 9003002017000365523092) (lf 130852286480472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 1153049061244076102) (lf 3350935) (lf 3350935))) (node (node (lf 40133315338247) (lf 85767007469592) (lf 40133315338247) (lf 40133315338247)) (node (lf 26941189365777) (lf 137997836812296) (lf 26941189365777) (lf 26941189365777)) (node (lf 8523620447) (lf 107761535320076) (lf 8523620447) (lf 8523620447)) (lf 3260743)) (node (node (lf 26939175854089) (lf 774704902915325980) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309023) (lf 1098963531162615828) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 7305703369191469744150) (lf 7449927751) (lf 7449927751)) (lf 783715955024183312)) (node (node (lf 1261056275853262868) (lf 8264925065921484406828) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 114912455614661) (lf 1044926383417786406) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657385143260479536) (lf 2097240) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 95668450803758))) (node (node (node (lf 1335443) (lf 6346391609265000529936) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 13422362688) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 1130538762373087342) (lf 53332287348821) (lf 53332287348821)) (lf 3424537)) (node (node (lf 1006739467) (lf 954857684640038936) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 792718755963994124) (lf 7717969971) (lf 7717969971)) (node (lf 1585320401323098192) (lf 96766553096206) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408225)) (node (node (lf 114910844559497) (lf 900805692481929244) (lf 114910844559497) (lf 114910844559497)) (node (lf 614467) (lf 140747891458070) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 17181212708) (lf 15638257865) (lf 15638257865)) (lf 95668450738200)) (node (node (lf 990895282651873428) (lf 963864884029259820) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128656485138570) (lf 1062946279485440048) (lf 128656485138570) (lf 128656485138570)) (node (lf 13724904574675183108148) (lf 1107975676206186532) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 116559171977268))) (node (node (node (lf 11074084997) (lf 7379481334988652527632) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765570287955020955674) (lf 9127526408) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211559)) (node (node (lf 86321394720901) (lf 123151745187864) (lf 86321394720901) (lf 86321394720901)) (node (lf 11584834534455200006170) (lf 1130538755796418572) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925351) (lf 1107963581578280974) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 29139004497941) (lf 7895981169550786134046) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736550504451858498) (lf 15570526312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315497005) (lf 129754184122416) (lf 7315497005) (lf 7315497005)) (lf 89620667170844)) (node (node (lf 1351843) (lf 11677466670) (lf 1351843) (lf 1351843)) (node (lf 5436416017) (lf 1130534361507938372) (lf 5436416017) (lf 5436416017)) (node (lf 2023657) (lf 1044931877553242160) (lf 2023657) (lf 2023657)) (lf 123156241842240))) (node (node (node (lf 2617434119) (lf 900799095412162576) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 139653010145376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810525) (lf 891787498916200456) (lf 1810525) (lf 1810525)) (lf 3473723)) (node (node (lf 87420906365067) (lf 123151745384472) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362575901) (lf 1062934733740933134) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 91269531746326) (lf 7852564549) (lf 7852564549)) (lf 3473789)) (node (node (lf 47830836387863) (lf 10603724830) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933703852103) (lf 891802896575283236) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144045712696983726) (lf 127556637229126) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087522846)) (node (node (lf 10847144912192639614982) (lf 5100716084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158293) (lf 1098987171132375110) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304358953199) (lf 1062957271447437380) (lf 141304358953199) (lf 141304358953199)) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 900799095143333904) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 13422362678) (lf 1450121) (lf 1450121)) (node (lf 48934106488855) (lf 138005219033176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 140751447720016) (lf 3178761) (lf 3178761))) (node (node (lf 79791760533807327459983364) (lf 1144000075715018776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719377) (lf 1130534357481406472) (lf 3288719377) (lf 3288719377)) (node (lf 8523603999) (lf 135249326424076) (lf 8523603999) (lf 8523603999)) (lf 3457357)) (node (node (lf 44531361882121) (lf 9371729701549977747484) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341855) (lf 747682760361295894) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 882787996242837526) (lf 6912794663) (lf 6912794663)) (lf 89619861864464)) (node (node (lf 253979) (lf 954857684640104492) (lf 253979) (lf 253979)) (node (lf 114912455614601) (lf 1130538757541249062) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679219) (lf 17181769832) (lf 7852679219) (lf 7852679219)) (lf 900815587818102830))) (node (node (node (lf 872488965) (lf 7379409277394614468624) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 123151745384512) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287332425) (lf 140753864188020) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 13624270987) (lf 95661001654296) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 1130512367516958732) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709958095056) (lf 9530179598) (lf 123709958095056) (lf 123709958095056)) (lf 3539297)) (node (node (lf 936845489248239752) (lf 963856087936237596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1663171) (lf 16845684774) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 114360350015526) (lf 7449976939) (lf 7449976939)) (lf 13086851096)) (node (node (lf 10551816850382935736334) (lf 117659287601196) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928820162573) (lf 1130537658700693552) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543)) (lf 10939269174))) (node (node (node (lf 13221601413) (lf 79169132593168) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 14362001484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2056413) (lf 135249057988616) (lf 2056413) (lf 2056413)) (lf 3162411)) (node (node (lf 6346382602072256233604) (lf 123151745204248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2056381) (lf 10403037198) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 96766955749396) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 46732801187861) (lf 7895990176750040891422) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023060679) (lf 16846258284) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307833233580) (lf 17181311024) (lf 130307833233580) (lf 130307833233580)) (lf 10469531676)) (node (node (lf 10773348923200854310916) (lf 11677564974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027391120) (lf 1130538759554515012) (lf 14027391120) (lf 14027391120)) (node (lf 2105577) (lf 140749300236336) (lf 2105577) (lf 2105577)) (lf 13422362691))) (node (node (node (lf 10134560903) (lf 9371846788543219826704) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 10402988040) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510321693) (lf 936823495189987336) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 96217938911371) (lf 15033171992) (lf 96217938911371) (lf 96217938911371)) (node (lf 499765) (lf 1130538755930636302) (lf 499765) (lf 499765)) (node (lf 15638241477) (lf 114359276273686) (lf 15638241477) (lf 15638241477)) (lf 3383707)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166964745) (lf 1062939682415673380) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712696983726) (lf 17181491270) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 783720904101576748)) (node (node (lf 1035923583015338118) (lf 116553870213172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045637) (lf 140750777180230) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445881521099734106334) (lf 8781695121958818873412) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 5829873768000938803216) (lf 1597573) (lf 1597573)) (node (lf 1044931881714614408) (lf 139646433067062) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 135804116164807) (lf 1071984265065775208) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178765) (lf 140753058463832) (lf 3178765) (lf 3178765))) (node (node (lf 9740205143287027277828) (lf 10603446296) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4362477585) (lf 698136016963354636) (lf 4362477585) (lf 4362477585)) (node (lf 17114587351) (lf 140746884317196) (lf 17114587351) (lf 17114587351)) (lf 3178841)) (node (node (lf 10035389090457605734408) (lf 1008892084880834588) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1441187619047702576) (lf 936833944711200790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577847527) (lf 1044917583902081046) (lf 16577847527) (lf 16577847527)) (lf 954852740864573456)) (node (node (lf 1269907) (lf 94563100786732) (lf 1269907) (lf 1269907)) (node (lf 128106595131529) (lf 891809493645049904) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 17181802604) (lf 16577880243) (lf 16577880243)) (lf 11678277678))) (node (node (node (lf 1409392645) (lf 9371657637358869921808) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 15033172032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691792317210438565960) (lf 82472499068936) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3490079)) (node (node (lf 24740957921293) (lf 11677319192) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161703) (lf 1044920335097200652) (lf 65425170161703) (lf 65425170161703)) (node (lf 843877) (lf 135249460641806) (lf 843877) (lf 843877)) (lf 3309923)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 13154607172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 130853024677926) (lf 16040943819) (lf 16040943819)) (lf 117658683621400)) (node (node (lf 999886538786652302) (lf 95661135921198) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1712209) (lf 1130512371275055172) (lf 1712209) (lf 1712209)) (node (lf 13798732086116386390102) (lf 8707746005082144538672) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 117658683621430))) (node (node (node (lf 7231862348606289805445) (lf 79169937915920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 1008922871206674508) (lf 26941189316623) (lf 26941189316623)) (node (lf 2056415) (lf 792708307113869320) (lf 2056415) (lf 2056415)) (lf 3359023)) (node (node (lf 774704907278172292) (lf 116553870213144) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466523) (lf 882790748645785614) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 9932832788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 954848892909928580) (lf 10603626526) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1035937878814244998) (lf 16509747227) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906668716) (lf 127556503011396) (lf 15906668716) (lf 15906668716)) (lf 1144021518205829148)) (node (node (lf 1026915284114751620) (lf 1144009971320061998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 108862053744710) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 1153051258790969392) (lf 2056427) (lf 2056427)) (lf 622659))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 747682759421771784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241755165) (lf 1062924286098604040) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 783705509597364358) (lf 1144031961552699416) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12684992669) (lf 792718756500865044) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 130851950936086) (lf 16443547845) (lf 16443547845)) (lf 3539327)) (node (node (lf 117658348609682) (lf 1144001175227039774) (lf 117658348609682) (lf 117658348609682)) (node (lf 44535120437257) (lf 1130538757407031332) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944145) (lf 130855843250256) (lf 7449944145) (lf 7449944145)) (lf 900814494413422636)) (node (node (lf 15637733541) (lf 622644) (lf 15637733541) (lf 15637733541)) (node (lf 134704470319301) (lf 1044949473161969744) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249067233) (lf 936857580050448454) (lf 17249067233) (lf 17249067233)) (lf 1008922875703066708)))) (node (node (node (node (lf 1597575) (lf 7379400270195359711248) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1008922871206674486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917328870719638) (lf 1130537662727225452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408145) (lf 1153052362329145452) (lf 3408145) (lf 3408145))) (node (node (lf 110510650499205) (lf 94561624227864) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686289) (lf 16845471756) (lf 11879686289) (lf 11879686289)) (node (lf 12986944728738600517712) (lf 675618015336906766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490139)) (node (node (lf 114908697059465) (lf 10469507100) (lf 114908697059465) (lf 114908697059465)) (node (lf 175926223028272) (lf 1130531059885998102) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959)) (lf 1144021517400522768)) (node (node (lf 10478164998020038606860) (lf 109962706092076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1044945627757707400) (lf 96767425839152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679253) (lf 17181884534) (lf 7852679253) (lf 7852679253)) (lf 13086752820))) (node (node (node (lf 4630683653) (lf 774698305845559312) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 1008923970718318656) (lf 130304812916909) (lf 130304812916909)) (node (lf 761931) (lf 96766150443016) (lf 761931) (lf 761931)) (lf 3260709)) (node (node (lf 81000834017446539126980612) (lf 4295393304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516157) (lf 1130534357749841932) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 8560081961807954444302) (lf 1925349) (lf 1925349)) (lf 3309929)) (node (node (lf 1220629) (lf 774706000816341022) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 13959913552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742797) (lf 108863462883376) (lf 7315742797) (lf 7315742797)) (lf 878296495806578716)) (node (node (lf 303139) (lf 95662612332590) (lf 303139) (lf 303139)) (node (lf 53331750395921) (lf 1044942876092203076) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001717) (lf 8560181059691454447664) (lf 17249001717) (lf 17249001717)) (lf 548928))) (node (node (node (lf 2617319431) (lf 79169937997840) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 123159530176596) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (lf 3408183)) (node (node (lf 25840603766799) (lf 954873077803057176) (lf 25840603766799) (lf 25840603766799)) (node (lf 9224227824150015983770) (lf 936833944174329870) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 134150351650836) (lf 7047258149) (lf 7047258149)) (lf 3375485)) (node (node (lf 116558702747780) (lf 963857187447685150) (lf 116558702747780) (lf 116558702747780)) (node (lf 44535120453701) (lf 747687708499165220) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 135253084520516) (lf 8523735087) (lf 8523735087)) (lf 89620801388574)) (node (node (lf 56628003266567) (lf 139649654702126) (lf 56628003266567) (lf 56628003266567)) (node (lf 14295916691) (lf 1062958374113345606) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 8781541999571487998020) (lf 2089087) (lf 2089087)) (lf 117653516156963))) (node (node (node (lf 13356032135) (lf 783712100156669976) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 891797947497889800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832803997) (lf 78074720927756) (lf 14832803997) (lf 14832803997)) (lf 3342661)) (node (node (lf 1187857) (lf 711654508132024348) (lf 1187857) (lf 1187857)) (node (lf 4362592303) (lf 891797948303196180) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 7305649325995941199894) (lf 7449944167) (lf 7449944167)) (lf 878287698908119056)) (node (node (lf 13745439023113) (lf 139648580960286) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333810761) (lf 891803996086911014) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726385) (lf 15570108504) (lf 7315726385) (lf 7315726385)) (lf 11544059948)) (node (node (lf 1368201) (lf 14227767348) (lf 1368201) (lf 1368201)) (node (lf 1098999269653364932) (lf 1130537660848177232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 1071965570348023878) (lf 3195139) (lf 3195139)) (lf 1144031964036055126))))) (node (node (node (node (node (lf 286727) (lf 79168327057424) (lf 286727) (lf 286727)) (node (lf 1351817) (lf 524342) (lf 1351817) (lf 1351817)) (node (lf 1098999269653250196) (lf 138004682096728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3482023) (lf 8781713137456840015942) (lf 3482023) (lf 3482023))) (node (node (lf 13745036271621) (lf 10469212184) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719405) (lf 1062934733338279944) (lf 3288719405) (lf 3288719405)) (node (lf 6510338079) (lf 114358605185036) (lf 6510338079) (lf 6510338079)) (lf 3293511)) (node (node (lf 44531361898505) (lf 94568469331996) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341879) (lf 140754333892628) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 792716003695263766) (lf 7449927719) (lf 7449927719)) (lf 878297594512916496)) (node (node (lf 1261056275853262856) (lf 94562295382060) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 128106595147973) (lf 1062940781927301158) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657385143260282928) (lf 129757942218856) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 95668450885678))) (node (node (node (lf 1597587) (lf 6420178585559972954128) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 622656) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603545) (lf 140753461534830) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 2885787659) (lf 963864884028997656) (lf 2885787659) (lf 2885787659)) (node (lf 133052920774802) (lf 882790748511567884) (lf 133052920774802) (lf 133052920774802)) (node (lf 141302345490641) (lf 107761669537806) (lf 141302345490641) (lf 141302345490641)) (lf 3440993)) (node (node (lf 792713258540826760) (lf 109961632350236) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 680003) (lf 11007123492) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 96768163708966) (lf 15638241481) (lf 15638241481)) (lf 10939170840)) (node (node (lf 990895282651873420) (lf 1008900880974053420) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928551710733) (lf 1130533260654116912) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662549) (lf 8560081975002093977638) (lf 16443662549) (lf 16443662549)) (lf 117658683621428))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (lf 3227943)) (node (node (lf 95117487743109) (lf 4295409688) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564861) (lf 140747891376140) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 8781695092272004923406) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 46731190542357) (lf 8264916051025648255006) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736542807803314182) (lf 16846225512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693613) (lf 130853695766576) (lf 7315693613) (lf 7315693613)) (lf 900827138327379996)) (node (node (lf 1368227) (lf 1008901980485582894) (lf 1368227) (lf 1368227)) (node (lf 6510223377) (lf 1098986071620747332) (lf 6510223377) (lf 6510223377)) (node (lf 17248985321) (lf 1062946276331159600) (lf 17248985321) (lf 17248985321)) (lf 139648916504640))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 698134917183275016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510321749) (lf 8560181037701221892104) (lf 6510321749) (lf 6510321749)) (lf 3506491)) (node (node (lf 87420906365063) (lf 139646433067032) (lf 87420906365063) (lf 87420906365063)) (node (lf 532541) (lf 1071941932995690510) (lf 532541) (lf 532541)) (node (lf 7852564517) (lf 96767089967126) (lf 7852564517) (lf 7852564517)) (lf 3506557)) (node (node (lf 47832447000599) (lf 963857187447767070) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874311) (lf 1130512369127571492) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407344877742) (lf 129755660517446) (lf 131407344877742) (lf 131407344877742)) (lf 954852741804097566)) (node (node (lf 11745419399) (lf 442420) (lf 11745419399) (lf 11745419399)) (node (lf 64327403610181) (lf 1130537660177088582) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304358953151) (lf 1071964470836396100) (lf 141304358953151) (lf 141304358953151)) (lf 14362894422)))) (node (node (node (node (lf 1138821) (lf 9663873040) (lf 1138821) (lf 1138821)) (node (lf 1908913) (lf 622646) (lf 1908913) (lf 1908913)) (node (lf 65426915254295) (lf 17181139032) (lf 65426915254295) (lf 65426915254295)) (node (lf 3211529) (lf 1062977062656868440) (lf 3211529) (lf 3211529))) (node (node (lf 9740205138888510980100) (lf 783713199668314136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 1107970729612066824) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101321431) (lf 17181016076) (lf 15101321431) (lf 15101321431)) (lf 3490125)) (node (node (lf 44533509398541) (lf 85766202359836) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819226783) (lf 792718756635082774) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 8707745990788493377558) (lf 16040927463) (lf 16040927463)) (lf 107212048007184)) (node (node (lf 221203) (lf 1008900880973856812) (lf 221203) (lf 221203)) (node (lf 128106595147913) (lf 140748629696550) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 130857722298476) (lf 16577896691) (lf 16577896691)) (lf 900827139535339566))) (node (node (node (lf 1409359877) (lf 711647911062257680) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 139646433067072) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287332377) (lf 76974940848136) (lf 53332287332377) (lf 53332287332377)) (lf 3522845)) (node (node (lf 7453250302387237781643) (lf 95661135872024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 936833944040112140) (lf 64324987297813) (lf 64324987297813)) (node (lf 140752589668572) (lf 127552879132686) (lf 140752589668572) (lf 140752589668572)) (lf 3162467)) (node (node (lf 82814444134824463330082835) (lf 1008892084881031196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1728707) (lf 11811553307) (lf 1728707) (lf 1728707)) (node (lf 13355938164705535279146) (lf 11140792358) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1335320)) (node (node (lf 10551960982613777399830) (lf 123156845821996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551661581) (lf 1107982275759226928) (lf 59928551661581) (lf 59928551661581)) (node (lf 65428660084791) (lf 7305793455477668479024) (lf 65428660084791) (lf 65428660084791)) (lf 10939367478))) (node (node (node (lf 11074183301) (lf 9664102416) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 15033172044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810587) (lf 17180983304) (lf 1810587) (lf 1810587)) (lf 3375405)) (node (node (lf 702640716170477700) (lf 139646432886808) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564843) (lf 738675560569667598) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 3277173)) (node (node (lf 117108525670547) (lf 8264925058224903012382) (lf 117108525670547) (lf 117108525670547)) (node (lf 118210990497927) (lf 15973179502) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307833233580) (lf 108864805060676) (lf 130307833233580) (lf 130307833233580)) (lf 13087506460)) (node (node (lf 10773348927598900822020) (lf 954858784151928878) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15034097808) (lf 140754334285892) (lf 15034097808) (lf 15034097808)) (node (lf 140753999134952) (lf 8707908134668730171440) (lf 140753999134952) (lf 140753999134952)) (lf 13423370312))) (node (node (node (lf 11208302727) (lf 9664299024) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 16845438984) (lf 131403519221903) (lf 131403519221903)) (node (lf 761941) (lf 8560226073697495678984) (lf 761941) (lf 761941)) (lf 3440961)) (node (node (lf 96217938911367) (lf 17046683672) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094009373) (lf 16845537300) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 10067050518) (lf 16443613413) (lf 16443613413)) (lf 3408255)) (node (node (lf 118208171532423) (lf 10603823134) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259986953) (lf 1071946881670430756) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 13959364688) (lf 7449976937) (lf 7449976937)) (lf 94568939159596)) (node (node (lf 11879637157) (lf 123151745286196) (lf 11879637157) (lf 11879637157)) (node (lf 64327135043605) (lf 140754334302278) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 17046986878)))) (node (node (node (node (lf 1138823) (lf 6346382602065745772560) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 14362001462) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 1099005862830047336) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 1071986461069115480) (lf 3244301) (lf 3244301))) (node (node (lf 9731907719) (lf 1008893184392282136) (lf 9731907719) (lf 9731907719)) (node (lf 11879702701) (lf 698139315498287116) (lf 11879702701) (lf 11879702701)) (node (lf 14967038111) (lf 8781695091172493295628) (lf 14967038111) (lf 14967038111)) (lf 3277145)) (node (node (lf 79724190736521) (lf 85767007682588) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441187619047702576) (lf 85222218203158) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 9076843001849941131286) (lf 16040911047) (lf 16040911047)) (lf 954870333050617872)) (node (node (lf 1269899) (lf 11543248940) (lf 1269899) (lf 1269899)) (node (lf 128107132035209) (lf 1130512369932877872) (lf 128107132035209) (lf 128107132035209)) (node (lf 16309182643) (lf 135255903092846) (lf 16309182643) (lf 16309182643)) (lf 13087653934))) (node (node (node (lf 2483134469) (lf 6420241635954756255760) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 17046683712) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691760790363645214744) (lf 6493929528659879837704) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178789)) (node (node (lf 42333143965709) (lf 954858784151683096) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1062934733606715404) (lf 65424633159703) (lf 65424633159703)) (node (lf 843843) (lf 17181032462) (lf 843843) (lf 843843)) (lf 3178857)) (node (node (lf 12013723795) (lf 139648446742556) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853765) (lf 16845930564) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 135251071254566) (lf 16040943787) (lf 16040943787)) (lf 139651063988248)) (node (node (lf 999903581552459926) (lf 95662612316206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 53331750395977) (lf 936856485035114564) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 8781532981377116962864) (lf 17114783987) (lf 17114783987)) (lf 139651063988278))) (node (node (node (lf 1105927) (lf 9664118800) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 1144031961552699468) (lf 61026184060967) (lf 61026184060967)) (node (lf 1826971) (lf 8560081958509419560968) (lf 1826971) (lf 1826971)) (lf 3457327)) (node (node (lf 774704907479523460) (lf 117653516058648) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1400987) (lf 1130511268139532302) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 127553281785876) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 116558702747794) (lf 86865714003998) (lf 116558702747794) (lf 116558702747794)) (node (lf 8486466154191170060422) (lf 16846340214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 783715955963707422)) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 138001997561926) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790460) (lf 1153052358302613552) (lf 208914994790460) (lf 208914994790460)) (lf 1597516))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 792718755695558664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 761885) (lf 1071931485487562760) (lf 761885) (lf 761885)) (lf 3547567)) (node (node (lf 783713206245908618) (lf 1144037459110920216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12684984476) (lf 1130500273425743892) (lf 12684984476) (lf 12684984476)) (node (lf 16443547813) (lf 134150485868566) (lf 16443547813) (lf 16443547813)) (lf 89619861536784)) (node (node (lf 117657878806662) (lf 116558836432926) (lf 117657878806662) (lf 117657878806662)) (node (lf 57730333745221) (lf 140748495478820) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944113) (lf 134154378182736) (lf 7449944113) (lf 7449944113)) (lf 900827139401121836)) (node (node (lf 1450151) (lf 117653516156980) (lf 1450151) (lf 1450151)) (node (lf 117112149942421) (lf 1071971070926241872) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249059040) (lf 8560226107782356140102) (lf 17249059040) (lf 17249059040)) (lf 1008922877850550356)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1008923970718318646) (lf 11745468587) (lf 11745468587)) (node (lf 1108007568553951382) (lf 1099009161364930670) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457297)) (node (node (lf 13490004101) (lf 94562295316504) (lf 13490004101) (lf 13490004101)) (node (lf 97318457409680) (lf 738675560435449868) (lf 97318457409680) (lf 97318457409680)) (node (lf 1585320401457348696) (lf 9076473702282449567758) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539291)) (node (node (lf 114910844559503) (lf 954848888547180572) (lf 114910844559503) (lf 114910844559503)) (node (lf 175926223011888) (lf 1071941933532561430) (lf 175926223011888) (lf 175926223011888)) (node (lf 9076870068535266164902) (lf 114360215797796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620666875928)) (node (node (lf 103914386137229) (lf 9371846803936382615596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1044949476249747592) (lf 138000521166896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852679221) (lf 891802892078989348) (lf 7852679221) (lf 7852679221)) (lf 109964249595956))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1144037459110920256) (lf 130304007577741) (lf 130304007577741)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (lf 3309861)) (node (node (lf 86321394720907) (lf 5100699672) (lf 86321394720907) (lf 86321394720907)) (node (lf 499755) (lf 1098963530625744908) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 891790797451083790) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 15944596496403) (lf 7379472335485979164702) (lf 15944596496403) (lf 15944596496403)) (node (lf 8412670170696942895236) (lf 16846028880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 114361021104176) (lf 7315742765) (lf 7315742765)) (lf 783715955829489692)) (node (node (lf 319523) (lf 11677384750) (lf 319523) (lf 319523)) (node (lf 5436448785) (lf 1062957274601717828) (lf 5436448785) (lf 5436448785)) (node (lf 2023669) (lf 8707755012281399296048) (lf 2023669) (lf 2023669)) (lf 1597504))) (node (node (node (lf 4764803079) (lf 9664200720) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 139652204838996) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056395) (lf 8707745983091911983112) (lf 2056395) (lf 2056395)) (lf 3424567)) (node (node (lf 25840603750407) (lf 622616) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548349) (lf 85221681332238) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 135249863294996) (lf 7852630117) (lf 7852630117)) (lf 3391869)) (node (node (lf 1237015) (lf 1008893184392478750) (lf 1237015) (lf 1237015)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485231) (lf 17181474884) (lf 140203773485231) (lf 140203773485231)) (lf 89620801486878)) (node (node (lf 10846928735012479320070) (lf 9371900848231422787630) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 1130533262130511942) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 936856480538820676) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117660831105100))) (node (node (node (lf 7305658333200028598407) (lf 85765396856856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1130512367248523272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123160135106716) (lf 81373255860236) (lf 123160135106716) (lf 123160135106716)) (lf 3162439)) (node (node (lf 9346855575561) (lf 86871887822876) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592287) (lf 936833944576983060) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 738672808166719510) (lf 7986815079) (lf 7986815079)) (lf 774708755769425936)) (node (node (lf 48929945346069) (lf 8265105202209998159902) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852041) (lf 1130512369261789222) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315529777) (lf 15838576728) (lf 7315529777) (lf 7315529777)) (lf 13087637548)) (node (node (lf 1908903) (lf 14362001460) (lf 1908903) (lf 1908903)) (node (lf 990909030104334484) (lf 127553751547992) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847)) (lf 702640708586242064))))) (node (node (node (node (node (lf 548871) (lf 79168461275152) (lf 548871) (lf 548871)) (node (lf 1908901) (lf 117653516058678) (lf 1908901) (lf 1908901)) (node (lf 1761367) (lf 134150821412952) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1153052359779008582) (lf 3514795) (lf 3514795))) (node (node (lf 40133852274697) (lf 963856087935844376) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416622097) (lf 1130533257969762312) (lf 35737416622097) (lf 35737416622097)) (node (lf 8523604055) (lf 127552744914956) (lf 8523604055) (lf 8523604055)) (lf 3342663)) (node (node (lf 44533509398543) (lf 95667980976156) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228243487) (lf 16845553686) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 8707655918795945803798) (lf 7986798663) (lf 7986798663)) (lf 89619861766160)) (node (node (lf 1269787) (lf 94563100688428) (lf 1269787) (lf 1269787)) (node (lf 110514274869385) (lf 1071947981182058534) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657385142991847472) (lf 130857453863016) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 900815587817930787))) (node (node (node (lf 7158066364012550996100) (lf 711647909585862672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 116553870311488) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348761) (lf 140754334629998) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 9597722763) (lf 1008900880973791256) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1130511268005314572) (lf 64324987412517) (lf 64324987412517)) (node (lf 141302345474257) (lf 108861181181966) (lf 141302345474257) (lf 141302345474257)) (lf 3490145)) (node (node (lf 7674638247921714299016) (lf 9371846795140289593372) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1614019) (lf 16845668388) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 107763280150566) (lf 1908965) (lf 1908965)) (lf 109964249595928)) (node (node (lf 8117414155484147122316) (lf 1144008871808434220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928820162629) (lf 1071953478740197424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547861) (lf 9076680881059448520742) (lf 16443547861) (lf 16443547861)) (lf 123156241842228))) (node (node (node (lf 10000375941) (lf 7895990169053459496976) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 139651399532616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810643) (lf 129751499767816) (lf 1810643) (lf 1810643)) (lf 3309863)) (node (node (lf 95118293082253) (lf 5100716056) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548459) (lf 698139315632504846) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 82473304375316) (lf 1892547) (lf 1892547)) (lf 3408241)) (node (node (lf 46732801155093) (lf 9371720695450234617886) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821732469624815622) (lf 15838576667) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 134152230699056) (lf 7315497005) (lf 7315497005)) (lf 107212853313564)) (node (node (lf 1400995) (lf 1144009971319963694) (lf 1400995) (lf 1400995)) (node (lf 123709085524113) (lf 1130537660042870852) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 1071953475720118320) (lf 2105589) (lf 2105589)) (lf 109964249628744))) (node (node (node (lf 4765048839) (lf 7822320286348798918672) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 698136016694919176) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510321741) (lf 8707754990291166740488) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 96216999387271) (lf 14227767320) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094074925) (lf 1130534357884059662) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 107762206408726) (lf 6778560549) (lf 6778560549)) (lf 3539325)) (node (node (lf 30238650327059) (lf 1008893184392560670) (lf 30238650327059) (lf 30238650327059)) (node (lf 44535120453641) (lf 90170356072484) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017663150) (lf 130855172161606) (lf 139654017663150) (lf 139654017663150)) (lf 963859941058854942)) (node (node (lf 15503581351) (lf 5100798004) (lf 15503581351) (lf 15503581351)) (node (lf 48933972254741) (lf 1107994370387132486) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887615) (lf 1107993268392230980) (lf 141304358887615) (lf 141304358887615)) (lf 15033720928)))) (node (node (node (node (lf 1204357) (lf 954842291477086224) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 117653516156982) (lf 15637815433) (lf 15637815433)) (node (lf 65426780905495) (lf 17181925464) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 1071984262045827160) (lf 3293449) (lf 3293449))) (node (node (lf 9740205143286557491204) (lf 86865042718744) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 1130538755527983112) (lf 4362477613) (lf 4362477613)) (node (lf 17114603743) (lf 8560081960708442816524) (lf 17114603743) (lf 17114603743)) (lf 3424597)) (node (node (lf 44533509398537) (lf 85767007666204) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325167) (lf 1130511268676403222) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 8560181045397803286550) (lf 15638257863) (lf 15638257863)) (lf 10939924496)) (node (node (lf 1286299) (lf 94563100704812) (lf 1286299) (lf 1286299)) (node (lf 128107132035269) (lf 882802294390292528) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662547) (lf 134156257230956) (lf 16443662547) (lf 16443662547)) (lf 95668450983982))) (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 14227767360) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972287513) (lf 78074452492296) (lf 48933972287513) (lf 48933972287513)) (lf 3359007)) (node (node (lf 1155085) (lf 95661806960664) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785684) (lf 85221547114508) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 140752589668560) (lf 129751902421006) (lf 140752589668560) (lf 140752589668560)) (lf 3195235)) (node (node (lf 10134659219) (lf 1144000075715411996) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 11812429872) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 127554489745446) (lf 16040960235) (lf 16040960235)) (lf 548888)) (node (node (lf 10551960982613777399822) (lf 139649520484396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947140) (lf 140749300785200) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826975162423) (lf 882802289893998640) (lf 69826975162423) (lf 69826975162423)) (lf 1335350))) (node (node (node (lf 13221666949) (lf 954842291477315600) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 17046683724) (lf 1433647) (lf 1433647)) (node (lf 1827027) (lf 7231916385199915925512) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 774698310208405636) (lf 5100797976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564827) (lf 747682759824424974) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 108861583835156) (lf 1925283) (lf 1925283)) (lf 3162487)) (node (node (lf 117108525670533) (lf 86865713987614) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035945575462789314) (lf 16846274670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906717868) (lf 114362363281476) (lf 15906717868) (lf 15906717868)) (lf 954852741669879836)) (node (node (lf 11611185285) (lf 963865983540887598) (lf 11611185285) (lf 11611185285)) (node (lf 123159329702032) (lf 936857584546742342) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089211) (lf 8781695110963702595632) (lf 2089211) (lf 2089211)) (lf 954873085252239432))) (node (node (node (lf 13355786375) (lf 954842291477512208) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 738675560167014408) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820701) (lf 1153035862943596552) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 6420178585566483398790) (lf 1008922871206674456) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499757) (lf 738675560972320788) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 127553416003606) (lf 15906676933) (lf 15906676933)) (lf 3441023)) (node (node (lf 86871553228934) (lf 963857187447865374) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933703852101) (lf 1098968479434702884) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976913) (lf 127557308317776) (lf 7449976913) (lf 7449976913)) (lf 94568939175980)) (node (node (lf 1368229) (lf 139646432968756) (lf 1368229) (lf 1368229)) (node (lf 102762974726248130400632900) (lf 114359611883600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445881521099197104318) (lf 8781713136357328388164) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 702640710196887568) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 15033172022) (lf 3154485291) (lf 3154485291)) (node (lf 135804116066455) (lf 1108013062084804712) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 8781713156148537688168) (lf 3162383) (lf 3162383))) (node (node (lf 13490004103) (lf 1144001175226662936) (lf 13490004103) (lf 13490004103)) (node (lf 97318524526737) (lf 698140415009931276) (lf 97318524526737) (lf 97318524526737)) (node (lf 17114587295) (lf 82472901722126) (lf 17114587295) (lf 17114587295)) (lf 3293529)) (node (node (lf 97316511015053) (lf 1008892084880850972) (lf 97316511015053) (lf 97316511015053)) (node (lf 175926223028284) (lf 137998776336406) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015)) (lf 963859940119330832)) (node (node (lf 1286173) (lf 1008900880973955116) (lf 1286173) (lf 1286173)) (node (lf 1044949476249747652) (lf 936845489918836784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224480056519836713138) (lf 17181818990) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939187252))) (node (node (node (lf 4630618117) (lf 774698305040252944) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 963886874261880896) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691792317210438467608) (lf 8559964864919107715080) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195173)) (node (node (lf 42334217707533) (lf 963865983540641816) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437260579116744491030) (lf 1130533258238197772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 106994141370981130044981282) (lf 6125057700878335901710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 14161207443) (lf 7896161312436369653788) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276696404162) (lf 13288824902) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 17181229094) (lf 1941613) (lf 1941613)) (lf 734173611149213724)) (node (node (lf 999903581552459918) (lf 11677368366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436448841) (lf 107762542116932) (lf 5436448841) (lf 5436448841)) (node (lf 17114783959) (lf 1153029268558086192) (lf 17114783959) (lf 17114783959)) (lf 13086851136))) (node (node (node (lf 1006706695) (lf 1143993478645465104) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 1144037459110920268) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728715) (lf 7674728314962298044424) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 1171471) (lf 123151745286168) (lf 1171471) (lf 1171471)) (node (lf 2056363) (lf 891797947900542990) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 129752305074196) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 116558232961156) (lf 86866519310366) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575395639430) (lf 2097307) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960495) (lf 130855037943876) (lf 7449960495) (lf 7449960495)) (lf 89620801290270)) (node (node (lf 30239724199943) (lf 117659421818926) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839151123) (lf 1044943975603830854) (lf 5839151123) (lf 5839151123)) (node (lf 208914994659388) (lf 891820484265033796) (lf 208914994659388) (lf 208914994659388)) (lf 116559171977292))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 882790748243132424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101305045) (lf 8707908112678497615880) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 783713206245908614) (lf 6346391615862070296604) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564735) (lf 882790749048438804) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845)) (lf 107212047581200)) (node (node (lf 117658348609670) (lf 117658348077086) (lf 117658348609670) (lf 117658348609670)) (node (lf 48933166948361) (lf 792724804284579878) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 135253889826896) (lf 7449747505) (lf 7449747505)) (lf 94568939356204)) (node (node (lf 11879637129) (lf 123151745384500) (lf 11879637129) (lf 11879637129)) (node (lf 134705007206597) (lf 1130534362313244752) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 1044943972181147718) (lf 3162371) (lf 3162371)) (lf 1144030864524427348)))) (node (node (node (node (lf 1335435) (lf 7822122127965194256400) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1144037459110920246) (lf 11611234443) (lf 11611234443)) (node (lf 1108003719927611542) (lf 1130537662861443182) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490065)) (node (node (lf 13490069641) (lf 94563100622872) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 747682759690207244) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457348688) (lf 90169483231246) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 114908697043081) (lf 1008892084880932892) (lf 114908697043081) (lf 114908697043081)) (node (lf 565315) (lf 1130534358420930582) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841)) (lf 89620801110040)) (node (node (lf 846763051944411276) (lf 11543347244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1044949476249731208) (lf 1044931880975925296) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852564533) (lf 9076689887159191650340) (lf 7852564533) (lf 7852564533)) (lf 10939367476))) (node (node (node (lf 9463472261) (lf 783705503623921680) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 13422395464) (lf 130303739076749) (lf 130303739076749)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (lf 3326245)) (node (node (lf 95117487743115) (lf 426008) (lf 95117487743115) (lf 95117487743115)) (node (lf 516139) (lf 1130537656284774412) (lf 516139) (lf 516139)) (node (lf 1876163) (lf 9076689875064563744782) (lf 1876163) (lf 1876163)) (lf 3457387)) (node (node (lf 29138736029715) (lf 774706002426953758) (lf 29138736029715) (lf 29138736029715)) (node (lf 1026937276495052932) (lf 1269848) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893005) (lf 11811881008) (lf 893005) (lf 893005)) (lf 89620667072540)) (node (node (lf 352291) (lf 1008901980485500974) (lf 352291) (lf 352291)) (node (lf 6510223433) (lf 1130533261996294212) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 9076689893756261417008) (lf 17249001705) (lf 17249001705)) (lf 116559171977280))) (node (node (node (lf 2617368583) (lf 954842291477413904) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663131) (lf 8781532959386884407304) (lf 1663131) (lf 1663131)) (lf 3359035)) (node (node (lf 81604190059559036492267526) (lf 116553870311448) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362575925) (lf 137998239465486) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 17181081620) (lf 7315693637) (lf 7315693637)) (lf 3416479)) (node (node (lf 47830433718291) (lf 1144001175226859550) (lf 47830433718291) (lf 47830433718291)) (node (lf 57729259987013) (lf 792723704772952100) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 114362497499206) (lf 140203773452463) (lf 140203773452463)) (lf 10940039198)) (node (node (lf 10847144912193109418018) (lf 9371909855430677545006) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929188018558074372242) (lf 1071965573368102982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1720444884563509310) (lf 8560226106682844512324) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123151745384483))) (node (node (node (lf 1122313) (lf 85765531074584) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 936833943771676680) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 26939175854093) (lf 8264852999531353325596) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523358271) (lf 85222083985428) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 9076536757075279380502) (lf 7047274567) (lf 7047274567)) (lf 774698305241579536)) (node (node (lf 48929945346057) (lf 9371909846634584522782) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729796874249) (lf 936839992360697894) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047094321) (lf 15972810840) (lf 7047094321) (lf 7047094321)) (lf 954857689941966892)) (node (node (lf 15637733513) (lf 15033172020) (lf 15637733513) (lf 15637733513)) (node (lf 1098999269653364884) (lf 138004279394392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3285391) (lf 8781695123058330501190) (lf 3285391) (lf 3285391)) (lf 711647907975200784))))))
set_option maxRecDepth 524288 in
private def p22230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10241a34efb86223be624b81b484731aec2904235847208d416d4ef78d3e191a11ec23d019d3bd626a85209de71844333868706893bc673686b49ddf09540f04421863e138c1f28332883f107c22784209ddb01ec73f4eeb87b21072774c58d09e6134a773c3e706651906193864080c70ad40314ee58a0e103c1a346d39daa017435d808f0c1f1a7c3074063837a018a30cc6d30c313b8e007800b02dd018e280806303c50d3e194834e9dc301d41a94edf8b6e05ca76ec4770da312342554177896e16cc35786d90da105ce0bb801702e53b6e09781508aa711dc255454f8aa612ec2a74ed988e202dc658854704661b8c328c6cb0ca13b5e0d0812f1c793b5627f8520836f0b241628491036d3b4e09781709da30f141de8a4c9d9f173c07b46bd8cce1af2766c4ef1cb93b2e2908ec98d6a1b5c33e8344839706ec01a822f03953b1e09781569d87029c06746ef829a3b0a258c32708ee0cfa257c4b1088a12ba36ac2b90dde197636a865c9d8b0c9c279833f08f60fe40d14ec388f6068a760c32709ee3a5c0a6833e834b063c0d24ebf892212aa75ec195031e033275dc0a701e13ae62f185609d6f071c10f80269d4b01747524eb58a160d1619083449d670c8403383468d9b18ec361c6c30d993ac616482d504853abe0e2851709a53ab62b3860a9d57023431bc6371d531b643064ea78ace1ad2752c321068a0234751c67d0dae182a1f7c3ef0dc21a3e36a868e8b23134c2e8859108c13a8617d83149d3f0b8c18b4e9d85ca1752198c31f06610d0e19083429d3718d4736c6d70cf934c60dd81ca9a5f09cc2b24d2b85d617522c7c5d10b1d34a618f84d906e20cc2693c6150c71346e2b2821d05b5163e2c784609a2f13641ba852081ab125c18885ee81a3034400680d4994f329c24e4ce383160c0c0b081ac83f30bec0fc4cb185de151c2ec4cad893e329e18c8ca58d4e1aa433841b5832206d20adc4710a7e38ba0aac155001e056a2fec04f067117ee00485fd0bf514ce29983a2994302a4067435780f20d5a311c49f0c07178471386a0882f1b5431143578652105c28c83568be30c3c003451189d60cda1fbc4db03950fce1f983f708c110de19483890a1e0d5211bc04f02ad07e6172831883d71b5c35a408384460a72040c12f02e9001e2e785f0800b042402c805b00ae01540028007192e338c67282671cd90016084808300b6017402b8055000a00046538d3b1a52099c0e281eb0972130c27c851103da358c68d84db0a421adc2fe86370396088c117854d1ac9001e084810b0102020c07d805b00ae015419481f91a563284692823701e600340038d2707063a2425c833a800f01546968e8d1a5e0ca407d80071a6614541ab8417086e13f469a423783f2016c0858d2b00ae328469681091a4a020404180fb04da34cc0038ca507060f2a003c0551d1a34bc27d832901f610dc1ab84b90986146469a8007075a180c6988d17046e153221bc0551d1a34bc26c8407086d07e6084810b00ae015473681f91a7a099c65441f980aa39b428d810900b6015c0fc8ca5193f0e0c74441f980aa39b404180571d3609a413381f903da32c46568603193d3a6e28d83290212020404180fb00ae015465182711d1a0d5c6a28d41080e136427d8d3f086f10dc2904e9989320f3274bc327038601440134e9587c210d2749c3851cd53a465738ae508c13a3e2ff86b68d2b13dc028833a8cf31a7c33c45ff8db218da21bc6b90bfe0f3434a8499086d3a361c48e6b8a1e3a2246dc3e711b518fe02681568c0713ec26c8005000239ac29080b70d7a072c301863e815b06540564e8b8d861a521a8c32906a13a2619483529d0f1454742c51b04e939fe1948e7e9d07073c0134e79890a26b2317ce790c5d3a0600e816e800f13f40034ca5994a34e41338d269cff146c1a94e7d838a07aa73dc12f02dd388623c8e209cf31bac3504e77829e05340134e758a3239ce19483569ce3399c24f4e6f8652146c1ab4e6d838a146c0f546158da61852735c4fb000d39a636c86768d231bac348464f8dbe193a733c6dd0d45399633c869f0c79001e003800109b20cc4731c5211cc319dc36c86b69cbf06440ca80f09cbb14bc2a546c98d92161232bc6570daa1b8272dcd850ae2361a72cc4c50996158272bc4b909761582374c61b0dc91b2637486eb0d89181630286c89c8b0bb47224e559c4e1b6a729c1c703920b6a728c21d049138ee17c8e3a9c9f38fc18b464b8c0a187408846278cd6187e36f86268c0f38fc18a45f98ce20444303861e843717e4325821a9c9b03b40db4e4b86560cb42304e4985260c62723c5410465391623a85410bb1390e0c48475033139061478293107138fe36e866a9c7b055c0d042c184c60b0415c4e3b853e0ae271cc4750bad1906279833c8ad318d42b3c6d70c8103de2b384c30ad103d607a801501ed19ce18a86098c1219ca356c5f90d5a12da32ac6cb0ca938de13186c50ca71bac3294e35825e009a719c191036d38c61ec83fe9c5f16142ec86c70dbb1b7c36e4e2d8cd238ae375862e9c531bc4319c6a90c65389e37586e89c4b0c64711c6e90dd619a2710c2f30349186e303862a863b044431386df0c35068e0c781a286370c7415d831a9c3f062423582e30331128e0c5848505fa06b2250c4a30872128270ec2f90635) (q (ReplayFast.packedGroup 6 0x195c1574fcb87b20fea7e4c5b10bbd3f1e24684ac9f8b03a47234fc388ee12b27e0c51906a53efe33386e49f7b0e8c2304fbb818e06927dcc243044215227dbc4cb0a913ed623c81a49d47016c1b5850b011e3a8c1a34fb389ce3dd27d8c0570206022271ac0711c693ebe28581e09f5b3dd40848eaa826304c4152465580e633fa131c4db005e183430585ff0ace0fdc0e68ec105ce085c13142c3805e04247558f9c800b023c002800084c7140402d8ec11e6a0a7c18082630caa0b0a7d5c0fb1d493ea624785ec9f4f01d433e4ee7805a3cbc33b8ee689c70fb4271464d8a0214822fdc5011a2d096e05181dd01be059c2fd425989b600bc28080570c1a182c2ff856707ee07343588ec11e6a0a7c173825904b6197c32682329e2f131478b4fa5805a0ddc7b74f9189ee3e427d1c4e5055a022431b81cc8cb7139c32d4fa180960ce27cfc1031d493e7626d8f749f3713dc028833e9f3302a42994f9780563a927cac031011d3e4e1b68ed49e6300ac02b8f309f23014419e426784ce024211cc60f04713e3e12e8ec09f1b0e0c7874f8b89ce3dba7c4c4eb071e3c3a320c04f0c813e1e2728f749eef13ac7bb4eef8a0a3bba7c2c07b1d253e0e28286a89f0301e47354f798a1e3de27bec505005603f47be4f6b87ce3daa7bfc50500b604147bec25d1ef7023475681e09ef30e247704f77870a0cea045c0570db23a8c045411580d204540538f009eeb00d41148d309ee7111420e4f71889e12aa7b7c3e706653db61ba8f6b89ce34c473283329ed321a4405816310553d9e03784049ecb09b4079465b807a0ccc1f08156857317dc32d82b89ec7016c7974f619e023d7e00e81748c93142c03382550c913c0628580670ace3c040f04cff84e2145c73e4cfd99fa102c67f4f5d89fe3b22796c0651e59186603086d904ae18627adc3f9067d3d6612b88449b3f130c2a44cfb9b3e33ea7abce590b713d5628a8e729ea739b475a4f518622125c7194f4f89b214827a6c6b51da91a9e29786a69e9739a435b8d169e93135c2904d29806e34a2271c4e306653d0e0b283469e5701146d1c4eb067533fe2078da299fb33f42048cfe9b3f102c2068d9e9def12440d9464187f21902774c06f06a13b9624b81b89db32d8c5b284609daf017c7954ec18a020782694c3a91a5119263248eb49c9b13bc19d40bd817a009a723c4911c6538f62f984ae8dd711e40d04687889e0ffa324c6870c920782369c36d0da51b7e0c78ed68daf063c71e46cb85de3b62360c0511d811afe1778e468d670da479146b180ae3caa354c05b1dfd1a9e1938ee88d3f019c77b469d86423b921fbc1bb07ed06660c481988357062c0d541af831606ba0e6c1bb0399066e0c4819a835b062c0d641dd837a07721a3c321068d07860de81e083bf06f40ef469b861a39321a4c321069119d61ba8f428c5b19d431646218d521882346c6a90d4d199e354868c8c23199c30846018d3e180234bc69f0d2d1a1634f86848d331b2c34c468b8d961a2a30ec6cb0c3917de36f85f6825b1b7c09646898dbe1a22330c6eb0cc11966375865880131b5c004452d8d8214b234cc6bf0a5912de35984b68cc71ac425b44438d3a110a330c6990885188634d84428587198c16145f78cc20b0a096c621025900262fb80088c0318040044f15831e3c5236cc0610db13cf623c8ebe8d9f0dac3674ee186523b820e5c4e103953ad60338eb48a670cac29945fd864e17f2288c3270a2138860c78e208b2f17442cb45eb8b9e17aa2f6c5cf0bd917be2e785ee87470cac1d1419f831e067a0d0c18f0341069e0c781a683a7070c0e94339864e0ce219fc327067d0d561948354854b072415243df865a0f7a0d9c191036506e60c881b89c730bc471c433b864e0cea19bc327066d03562e780d48d2b0c9c34a4cb780c2019c65b42c787b21062126c3751e79078e28081bd1e76078a123c247058e09327a3c3871d113b9e1ba8ee69e8b028c0704f4380763b9a7a0c06f0cfb145474441eb89fe19f40f58ed48ccb13bc787462b8c560b0c35486648c93199c3244f3f888e106233ec3210cfa0d1c20381748be3124c2f84f3d8076345c7308ee68c47120c3114f3b9d4e1482765c4d909fe3b2a773c31f09b23b9a35ec05b0a421af47974f398c4e0c4a796c3211e5939be03d8e6e9e6f13b42a44333863e0cca79ac1bd03c53cce27f83449e6303f40464f2f805a06040474f2d88160d1a777c1bd1ddd3cae2808efe9e5302a42304f2780ea39ca792c10901193c8e26b8ed49d7314bc75c4f218a62118278fc52f0a911af635e86109e3b3ab40444f1b8a1e0d4e194806f06a5185e36b86168cbf1bac32f82c29dff06f477f4f1989d2397278bc4cb0ac91016194850f071a0d4a200c401088e101219ec32706791a061a2861981c218643404f1588f60682789c4bb0ac93c4616382729e1f0c9c025833a9e0f0174783808e848309042a54f0d898e13240134f01849e03ca77bc321056a3b947808ef70d093c2e19484e900960e1419d46d98a060d12367c05d0a0d1abe36c86af096d024e36b86ce8123029c08b80f28003024400080929e130c7c01883329e0f184433386871d693c1629785649d5314342b246318c3e18c233bcea90ced3c0e01884209e0306f428581e29dff094c0f04efd849e03e2283c3210a0e) (ReplayFast.packedGroup 6 0x145428c8c2086af01741a3405380a618343078e690d761bfc68b4053920200c426c80531cd21adc2ba8d1709be3b5427c8501065e2aa45ef8b7b1e62195456b432f865e2e246108ac119fe3cc4574432f86ae0cbc75c8ab90c722c72197cb230c722b12029c03109b20cbc33a833307c229a4084808d00a6016c0c7815515e1014e5348109011a01740c98195038a07bc5398afb00a62052539c18f02a929a60c781551529240653289010a0229cc0f78a6f1f3a18f433c86fe920300dc26c8193031e148412686b714d239a42ff83331f660f84537804d02b1205619480268dff140427f84fd09f613e437f881515122a3475c8a90902b3c0c40a8c1d18523ae4615481589da205478f8c20902b13b42c685bb184a2e343bbc52f1d5d1bfe1948a7b17ce2fac78185bb17c518e60bf800480a3136426d8b8f00a22d7a26fc4fd0a4106ee0c981951e1904f62da8bbd0b2d000e0018b2e811304341d4883a80072d2426f82c905aa0924226845b14ea000c044822d027a011402083fd0376026c31c86ff176a3044086883a8dff0e5480f4639845a0eb44d0883b0dfe03fc0868ac717b62bf20ddc45b089a011402083fd011208b431c83ad13421bfc57f81bb0cfa2bea37fc3e7167d18e60228b328807028c07f80ba83770d744cc413d800629aa058cb3706be2d0a044ca65008a010c02087770af62acc04485c51589022654a8a9d154a113422d8abd08062b8a001ca99000615ec5a14003821208b453a84df00520b2416a8249031e2dd40dd84e11eea18d431e860f0b922d34001832100ba3eb4044836106ce2ed45fc804f15fa0ab44808987016204f400440038b9213847ba863d0c1e18e430a863503760424116807f00520b2416a824920460d6400180890dfe049c7d3901c8dff00a40c7883b102a1bfc1d58c110162013c004813d15f9000e001805701760eac5d1502389c23dd431e860f0c721854084822d1f5a3cc400180bb0756304456d8bcf070a3e9a5a6cb7509c23dd431e860f14ea137c014819503223a348118fad1e62017402d8ad7169a2dea811c5c9203a0dac2e58c0ca03b0b2411682d504922f8c226845b17a60ddc5d8804f15f60ffc15683e91315406680c8bcf06fa2f4a80cc36706d62fba5d1cadb1f4e2f3a5bac20716e92c0e2d0814b16052dd62e58b748cef0cc433b808c96d706540c88b4d84e203e2571c3ed055a262a55ac05b1ddd2a160ca8191150929d62b88b4c8eef1ddc80c8ab48eef08a41168b6a8e771cec12b8253170d1cee22f8455089a116c56782551d2119ee0ca819101f1137e16482d504921cec5d18aa309be2d7c1178193032a1ddc1d583ad172e2e3c1938027038a130419d861187220e3c10944df95462e8c16482d50492064c0c7819503863a5c0138b8f06520eb426f803717261de43a380b30e1a2b8c3e38331013e19ec53a861120452b8e1af8361173e082453a479196f2094c569473b95c60b2416a82490e76064c0ca901d045608b454e81c31d2e009c3c88c110fa91e461168329155206540c9822b153a3a5c5528a9f05aa0b3c81382731526094c2a38790a04f019c2858bdb14ca00c41b09025832a064407c8e5f049e03ec7bd50219d5a023280ec2c905aa09243be4efd85fa0c5a3bbc193032a1ddc3bc8026982330441d583a71549304655683ad17691df60c981950ef61df40134bdb8236397a571c2c905aa09240c98195156a2b8c01381c316d608a43bd4bbd8b8a17b25c2c387070a084a571c2c905aa092439d8b85156a06540c8832706522ef45ed80370a16019c6088b6b0452139c6988ae30c69304625f81d295c7159c77f81e11dfa2b8a542c11b01dd1cee0c98195038a009c1938329203a2ad45de8bdb006e1cec5b581f103e62a14608810906f2017427f84d90eeb08e4046473b864e2ef401b818f04521de439d80b50eea30441938bbd09ce00dc1948bdb03fe2a141b090208eeb1c041948bdb064e2ef41af83f70eea18f404f860f150a408e02e808ca03b4074115853f0ef1408602e8faca03b0c9c80e822d0ef20eb45b081f3203f15ec5dd501d953a07cc2bd8ab2a0372ae42ba8aa2a03308ac54e4fb1832a06440008fb101f603c454950178172066a80ac4ef09da0fea809c4691c9e1762808c2f9056e0c5c32ec65d0cd9403e23d80ab014e118416581a4a01b11ac32b500b82d605b40135009873e0e642878e72a00f18bc24e500585da02cc0cd50038a620e8a7ffc2e105023ffa800c30f04f716dc24985ec84ef09ec16682769963119c7e78cb09fff085c1194fe79fce1762711c48f0be60c3c2f746e19c46177a141c21705061b2a1f8c3f10dc13ff6185848b0bc13fee24784ac8d930ee43644ff988e217627fbc0771cf53fd623b8fc69fe704ec0cf4ff1891e17cc256468f88e232c21f8c68f07e1180630084b69fdf0bfc2ef4fed85d616842eb46898d92161421f86890d8d3fa60628fe89fd7156c2f04fe9817e009a7f3c6210dc93f9618a8fe39c7e17627dfcfbf075d0abe17582af0bad3f8623c81a29fbb0bcc7ee4fdf891e12aa7eec4791f753f6e30285869fb30f6420d4fd7818e067a7eac55b0d913ede25e8fb69fa70f2c2574fd1877a056a7e7c6e50d1a126a364c6c90bc11a2634483b09eaf144c7ab4fc5861a3f127e6c519069d195e0a18198855f))) (q (ReplayFast.packedGroup 6 0x102c79686831d163a5419f42698a2e09a47824a858326065426684cf004d2a06289856494f7047472f4a67849e299a53bc1810da5299e2b381e094cb00ac79880a301bf037c30544b5832606540e2807b004d0776273803d1d5634c20b3c05b0119037e0de86170ace07840ee80df096a059c0044839891606ba3c8cb9717ea3bbc5bf478d88ea0bc42ec477d9c5a0c5a386cb9f06da2e4a380c66b06251bee328866e813b1cec422409b8852058c58a40898b6e1062029c17f08163a8a021c003165e2a6407f8109159601a453540038006014c0218b2f153203fc3be400380a61c3404f809d165e0b540c982c9032a000c01381c30486022437e40038086014c38680030cf2027c1ac8b2f05aa0b240c786fb15320814121809b01721c0204dcb25166600f4273809b1f651df65ed8aca8e1b014c386804301320f2a386c193032a1c3425f84c1004d1c36001805305aa064c16481950e1a009c266877d04122b123bec19503261c3401384cd000615340ca81930e1a009c0dd800300a6010c33c8b2f05aa0b24167824303e21df43c68b790f2209d441c8bc08efb0b54167877d17060b541678275182620e612a87948f1b0ca416a82cf107209d4542873b0f1a0d7c539483983761e4616a82cf0efb2f6c1398f048e1b000c16a82c90386133c562467989de01141c8833a816302c4599404380a607ec021409b9cca0cc2021c09b00861f1a044ca671531010e04d8e5f01362cbc029804305920b5412180890cf21a0404f8fa68d03117c22a844d08b62aa41148ed88cf302643be409b85920b5402182431676014c5978003059e09cc340809b0e761cf440d8229106e3e7431e86790e1a34a43c8470d821a13bc022870d0dfa027c19d483795c2094c5c1481b96b6094c566473d8a5e3aa204dc681059e0b5413982c90086090c0c7809b0ed61cf405c878e8f3b2d6c76b8b6881372cec5978681021a0b3c16a82730112014c0c98195106e026a386c193032a0c9c02280268d030b3c16a827301122cec0298b2f15522a7c549810704a60ca40c981950d0206ec0138e89013e1c0a340c0991089022659d8053165e0b540c982cf032a1c343ce827301122a7c549810704a61e4c04dc8450132009a044c2cf05aa1e74139870d0592010c1218b3b00a62cbc41c8a6510360ea453b86810452266404d80888d0304345ad8cb7159a142c05182530d0129de0c981950fa2009a532c2cf05aa09cc41c810d0326065402280270f92027c3874839832606541ad881b008a06ec01384cf0aca1cec3c9481b96c22b4c5bc822904a626023cec70d05920b5402182431676014c5978a990f8e1e74532881b06ca0d6c5dd481b821a063c53b809d0132218c40d80b9107129de0c9819514ee009a532c193032a01140138a6514ef29dc04f8e5e94ef1dcc533c229164929961b2836317f91e76001852f05920b5402182430f391f1e16a82cf15491c3616482d50086090c00184bf099a1532021cb3b032a064c0e180530086009c41b8b2f153206540c981c30086009c74b8b33021a0ea41ad870d013e1f1a41bc329166d1c1616a82c91e3207cc121467b8a163a921abc357176e0dcc5f7435786ee0df45da41cf811a3ab4777415980b63c74777405380a62d0c0ac8b2f05aa064c16482cf032a2b8c1218e97039e29945448a7706ae29ec0f982751502186433d8a668cab2a7c5c38b7b0c322b3a1abc1c3032606541ab41cf85920b54571824302b22cbc41b81f30e76195416782790386064c0ca81cf004e04943824aa584ea19ea420c02b00622a9241bc2c905aa2b8c1218159032a0b54167819101f207cc13a4835906a0a241428836906b20d4147884095c7153c00145979a4e02ea0acc0030a5e05643ce8596953b00bc0158a9c8f3b13a42a5459780a62d0a0acc05302b22d0a1abc3291d050cbe203835682b31434001852f05920b541218ae308aa0b3c2e1832f08b614340ca819305920b541218e97000613c40e1852f089a0b4c2e283fb0b2e134c00985c50326063c0ac85290f9e1e74581874495c706540c98e9706b219f455e8a7b14ee2a061ae8a80957b2af41b0837717a52af65d8836b176d014e00182d503260b240ca8053157a2b8c74b82431d992b8e1ac867d15c62ba61c08379176d2b8e53d835f14ed2b16121855095830e041bf8bee94ff29fc1bc837f176929fe53f837114ed2af60298359165e2af4560836d14e6147c4804ac195822cba55ec053165e2af4560c57515112af60ca81931d2e2cbc1bc8a978aea2f0254ac2d5059e06540c880f91d0a3b82548c6ff14e5014e0298b3e951b15d46014a7580ae2b72539c57517bd29be30786bb1e9d29a62ba8b2e920339fc109481580561bfe27f8ea48cab040c0848a928c33028c07f8618865f17b42b04053965e064c0ca8053065e299453b8e9714de3e742ba85ff15121adc0ca81931d2e29bc26d8ed50afe29ec32a8a7e865f2ccc597800305aa064c164818f032a3a5c121832f153a00bc37f86bb0c1e3ec40bf8181152e2a540278eda8dff06540c98e97153a136c2ba8ed50afe2ae45548aad0cab0e0c33e432f89de1bfc32a832e8dff06540c98e9709de15d472e8b6c8cab136c7ce86399d1e137a197c02b1f3a0b0c2ba863d00ba016c307854d065e14bc5ef4053965e014c001432f865e) (q (ReplayFast.packedGroup 6 0x2340c0860d1f4617fc3408bc481a3037c02880010652034425a804b152e2e3a068c0df00a2095c000807b169203440c38bf50aea2e5a068cb8f16f20d1c02d8b8f15a6040c068808c830f13bc7c640d1971e1cec2a6407b969202bc0c3818f032a002c02a807b00ea034c75e8683047e03ec5718b61011a2de412c8ad28003014406f8b4905aa063c167819500020344005805500ea09cc5568ebd01a603ec111823f011a07745af881b0a991a0e5cb869f16fd0346000825700a2037c5a480d103d307a45bf805b0d0507a616a82cf155a07a413946838a021a0a34fcadb02064084358468396920b541678aad204a09ca068c00104ae014419480df00fe03445bb805b0d06012410946838326063c0ca8ebd004e034c07d81c3044607745af40d1868e1cec06880570a9a19d6081808c8a9b182c2b38ec115950d1e06b80d18aea0d1a000c25700a2037c0008b2f01a201ec081854c81a30ca425a8049008e01ec5b580d10ce919fe0818ada81a303ec0c780d1044619fc02b81031dce2e6a33fcacd1ed62b7233acaf302062b1a000c0df00a20ca425a8049008e01ec5a4800115e62bbc2ba8b0116d62b1c02b81dd09c7088c2a7400180a20ca425a80df0092095c000860d1cd217fc27186750cfe2d245b38c070d030fdc27682231cb919fe5468b9a800301ec046800100ae060453a8b6b0a9b29a41a3c45f08aa113422d8e9103d22fd212bc57f165d074e5b084f1039f08fc0e9405181be01fc5a4825700a2073c0148031005e00b438683470766063c0ca80d3047e2d841ce8664868f2d240c781950d02034c11f8b6115de13bc19f83f916ce1a0c5b7879d1d4e1aca0e7c18f032a073c1a380fb01990d1e2bf81cf0dfe2d240c78195179e3af408c80d315ae088c11f805716c6023431b83f6839f2d2429781cf0092011c0058223018a0d1c2ff83f716490d1e2a681930322183433f808d011e040c59b84ff068e101c72f8171158e05ec564454d832a064402e805b00ae2dec56b827101dd073e02480470096063c0c880d101f6073c306808d00ba01647718b10839f2d242ff81cf15ee2d8426d81cd0a9a0ab42768bc4839f39a437f8afb0cea2f4a028cb49031e06545c9805d0d3e073c046860d0c1e17fc35d8a7301a6014476a4a739692088c11f83f716bd073e0c78195039d1a7e02e818f032a03ec34f802901991a7e07d818f032a033407d869e84af037c12b80fb14e62e4c02e8ebd00521a7e27f818f00922d7c06882230d3d29ce07d845f08aa113422d81030aea3a4475e800b1cbd1a7e1fb8e9b0689095e06f82570d3e2a42533c22301a51a060c781950d0203340698119102b08fc68e469f969200a401785750d3d1c3622f818f08aa113422d819501c23b6234fc18f032a03845b64681831e06540708acc84af037c5a4818f032a2ba40e7c029039d07a608c8e5e839f00bc5af80e1847e034a06fc00301c201cc0f480df15962dda06fc00301c201cc0f48b4901be095c0e786810056406a340c50100060154021808d0c16159c760868104aa3a945c946818a02010c7528bde839f000c02a8043173e2acc5c18c130056073a0f4c0df169207a412bc70d15fe29cc5eb41e981c22d24297800300e201cc06f8055008607a412b8aa916f62c44015808d0c16159c7608063049e2a045f342578086000c02a80df01c201cc0388b490a5e07a440a8a9883d32f5c5598b83163200ac285869f011a305c3058a671501038606f800300aa010c5a481e90d022f5c5c98ad71552028c5398f310c16159c30b8ed716f60384127825717be145c7824a7386b20de434a8bb08d03000c02a80430d020db427f8f9709fe0db45498ef315890cc626c83308d03000c02a8043173e2acc570802b15fe023430585670d022c6403b8b830d4f142c354468196922e7c5708ab300062bfc30c8c130a5e010c02a802b011a182c73681e909e2037c00d807f02ba1a7403e8c170a2e3abc340824f0b6a15aa340caff00aa00ac046860b0c2e3d120f4c0df000601540218b49153a1c34046860d0bfe07a45eb8b930d020fdc5b141e980862a745a480df0e1a1bfc001807f042607a403b804300aa2a745a480df0e1a02343058e6d0c1a17fc00c8b9f16d22acc5708b191f663eb430c869d177613946098c170d4e3052386ceb10e1a2bfc5eb837917623b345394aff86da0dac5fe4af1959a1b645b64ae98e1a2e4c5cf8ba709f63a9206fc00300fe01ec06f821295c70e0c7264aa5973e0de45c74aa38a0a3bbc0f0825d15a1037e167800300ea0b5403d827300aa2d2406f8aad15822a945d38b8f16ee2b445cf8aa306f23df2552caa515c62b942ba8ae095c72b14305856715961ac47c18c1295972e0c2ba8b8695830e0c34a4aad8a5e14542b24aa586b21a545748a6597760ddc5fe40df8006010c55280df15822fcc1be8bfc81bf01d403c807b00aa037c5598b1915c22e0c41b8a6481bf015403d807900ea15fc56d8b13155a2dfc562802b0146094c06f4ac59e622a62552c2cf000601d416a807b04e601e45a48b7715a22e7c5518b0d172e00ac1bf8f7f1e622e9c305852f0a2a159c0318bad0ac6178c5d74a9f9ce21762544cb7f04a62b6a32ac65516ed1a0e277832716ce0e040e2845f03261154226845b032a013c25a80271db201dc27f8b0902fe) (ReplayFast.packedGroup 6 0x99e03982668a13019c7d7450388da3fb2279c3771e0512d60358ed288bf0bcc7dd406580ca1a7222dc6071a5511060c8869a809313c402440b189e602c221bc3931e550b4e1858e2b1c4e122c16981ad0b56057420e435788ce0ee424f434988e6405a1a3c1a3034a029c73b4345829e069a169c30b0bbd0ac6236814505e2066212dc4871f910566239815884b3120c24e425782c2128a0f4cab1155e11820e9ce270bc2177422082b10cbd073e2448163035906ee24b83110bd9065623a819a82f3102464d4159816a066a09ec3111dc9012602481ce824f00bc26d86d281c3016c76040df9cd2196a058c04f1eb502761c98f1a813701ac040409780ea29ea03dc5150ac1010e15681cc805301c40bc4001800229ac0148b49008602541ac80e1000606ec03d86651d12025c5e98bcf06de2ec204bc097176e0d8c5da409786ba0d6c5f7406d96662cfc1ae8b36808700a40708095013e049a014c0e100523af40014029812e2d2416a8455059e116c0ac8003008601bc036806900d609cc20d8029013602c45cf8b93161a2e6c04e840b10d102c60ac800300860b3c03682d500d209cc04d802900de115422d806b08362d240c88837013a3da4585825315910276058867901be0d941bd8bd2813701bc22a845b00d6106c0c88843108e209404d8802805305640018b49027a0274167806d05aa01a4139806f17262ddc0f48028813b000c03482cf00da0b541398043013905660708ebc824f064c0ca87c90f9a009a070c00b007e000a06fca89172d01ee08f8ebc80a300f42738d3080532e4c0338ba7032201a40358ad115462c3412e864712921a141a48163116500065a4802900a201ec0008abd01be406203dc00100a201ec00180790a1e0d6422a845b0b8610741a7407b80a20d645a486650002172c59983771819014659780291692000416a8193031e0b3c0ca80e101be01ec0288329096a0e247bc8273155a1cec3c4802700aa01e40938ebd01a603ec111823f04b1049e16782d504e61cec3c3878b00860234306860b0ace185c0938aa30b962e32093c45f08aa113422d8ab9170e3a4412d8b1c81c30384028c051166d0386093802900022d2419484b51e1603840ac8e5f01f6074c5998329032a064c01381c3031e034c111825683a7016c5944159865200a425a815900b6015c5674159859e0ca401484b505aa09cc59781950326038401381c3150a049c0008b491e16143c2b2815881c3049c0008b491e160ca401484b5165e0b540c782cf032a015403a827303a603840ac41d38a1e3c120acc2d302b215dc5da8791006240820acc18f032a2db45e08a6703b9049e59780291692000403f82d5059e000c021801b03a612d403a815904e6049c7588f190139074e59780510006010c02a8b49000213a403f8aa900560234305856703a601cc5bd8eef1e3e2f7a0e9c04305aa0b3c56b812703a62f7c13c8f5882b3081c0004051800201440ac820715390566028802f164a2d24014818f032a038203dc02f0062063c0ca80df108203845b0405180ba00a40008b49031e06540ac805100f6037c75e811901a603ec111823f011a182c7368af103ba2b4c36c8bc080f701440ac8b2f005200041a281f3068e0b4c02e808d031e0654533807a868f07141a0807f032606540398027064e0e643e6434585aa0b3c0c8827503d20d147d580f4868b07a475282d3821e19fa12ccb3304af0774592415980062d24000815903a601c4039801909d2143400d852f09a60174021808d0c1639b42b385650ac2093c7d78b0b0d3a16d45c441d38a1a14bc16a82cf0e0a34ba0acc05d008602343058e6d0ace2cbc000815903a63a94259850315723eb40f98af082b3010c001807302b107a6281850b170d074e1a086550e763eba0acc67b1d4a140c5c3413d8032006c274852f0a1a134c2b08455059e0b4c22d813c81bf0e3c7264029965e00040fe802880f7183430585ff1cda0d1425985031a622db2028c00102b22d22014c07b00a22d2400084e91e3e002c001804b16f22dec1b08029170e1f1c2818f9f159d01ee00580030096014455e8b49000213a478f81d50052002c3e3807b15ae1924572407b80b6040c046860b0ace39b47778eb517bd014600580030002037c03d805b0a1e0124023804b005200440058013169213a41ab805103a62bbc57e810f011a077430582230ace3bbc78c8b0083a7012c1ab805b009200a45a481d30c1a182c73485671dde07a408782571f4a2d9c60181dd04463c6212bc0491692139c0ac8b6c83d334747c58bee83a70234797810f17dd05662748f1e80a30d5c02d8b4915ee2d845da8bb700a2043c79781591f46182c5e08bc50ace14bc269858d17921424354902515a5061e0c088da81bf00040fe8b2881a303444028145102d03460a581470ff901ee005819308aa116c0c884370b8605bc20e405183022eda000c07f1692037c00083590cca2a94028836d06f229fc5d8807b00160124480407b86522d240c78195096a3af40698b790232088c11f850115a62d84354802f0ad20fda028c00101be2d241ac866514c900065a180df1692063c0ca805104ae00040148031005e074c06981871029000612b805101be2d24000807b01a207a403d8b49065212d45b5804b008e01245698b8f15ee2d8402b8103176e)))) (q (q (ReplayFast.packedGroup 6 0x10b44184bad85ca3bf247bc0b511ed2e9e3b5870305021bf23b5c28d050e1daa5d1c4c1099e15425cfc2fd06312e6e5858103020e31025c9cdf31c120db46354b8989de0cda3c5c4ef0f152dde08180ff18592c2e6518b0b1a792dbe2429007035923ee05b80b311f52da60378128962738fc18d4b0185ca181c5544aff890a0bf4317c49f0c5e06ba433c42d10cd29fe00a8f5e92fb11ec22f45a58b4a2c4a4aec3490c4e199a3e4c2f10c3e1b740ca8a7f015e2da231bc6551caa1a722eec3d905a5164e72a85d881df03bc1498a3284df25f44ae41bb811e18dc698415988f60692077c1bb0bba0c3c13d8159142e28cc1728837063219a47158b0112f100a607780288377056407d80f50f9203ec5b741598bba0c4424b81b51ea2056406a81bb031e173c5c48b7715fe09bc179859305b52e266a585dd0622125c0ac85cf17122b4c0da8b93172f0c4413d817497270bcc0c78135025e08d40cf4b898bba03ec5c4465d85f219725c7cc81187603f46514b8d801a002c07840ef803a005c0774b898daa0a722c9c1350b260a92276c4ed0b512e1e712825a95ef38fc75041ab82c206aa55cc50314b50d1623d82f301920d1212fc30904bd17762ee8a628b07140428285828bbb28cc2ee829315ed17762ee81f5049e082c100820d189a348c6c58d370a02136c07085670d6a14841ac8ab88bbb28cc1498af713b227fc51982df05fe0a4c18d86691c4e156c2ee85ab0caa10e433586dd041a175c2cc85cc97070b942ec459198a631541b48c508a3314642c84b7f801a00740ab4b7b81ee1472515c6dd0baa08c632785f7054e08c246dc53f11b5205e40b85ec92fb25f4475415993fe28ac0ac8932945728ac48f4b7983a2090a0acc293063619ac30f815896472c8c7214b7785260a2c4e24b759a8635142b68d4096df3b441e68ca896db007c00c80ee96d716dc7754a2b95ba28aa5b4c537048d2b761788adc96cf011c0a84ab386162aca57ec2ff15f92d8e1c580a096c30a7c8084b5f87fa0ffc2d3833a96772cec2f04b5b88ea2cda5a6c4c9099e15825a1c01d001e0332592c5a108da051c157415985d2056459288e2954b0b8c55242b79c8638e409d82b6967f0bac34e4b1d963a1ba42814b3b85e22a4a59bcae90bd92ca6531855b13b109960b28264964b050c7214a1f85f20bfc50f45f98bf20c6a36ac0d504da3d4215bc5991c6106ae18186591c560adc0d581d501ae09ca132c3050b621b5412d426184ca0afc130465d9c7619741894b23855a38e258ec2e908de052c0cc4b198cd62aba58ac04102a12b7656e86e90d391a7e181869e9627169c2694b11803e00440664b0d865a0c9c1fd4b0b820a30ea382c55d0e09054e00581529613005400580ce90730c2c41c43c387862912581ce7b03452ace18b8e2d15652ae655c88ea96031a7c52f4aff85260a444cb497d82ca05844be4afd9526178213ac1c7038a09d257dc0691d751bee37d866785c20c62314c07902e90ec633383b0846718a41194af195e217620e9c3090ca6074a300c2ff0631075e0ec81d70c0106e624a81b895ef17d46a54af39c7e38e2578c4390bc12bbe22c844b07f92ba63138316908f08744234689877a0a2c184855b0d112b8e2378ae295cb11bc1718ae3828a0662570c4c7099a158256ec2f102b12b6e1788e4295af03542e0873a95230c2c2458a911ff92b4e0da80711c652b466928ca304ba3512567c06b02dd2b3601f80a095971224185825b02d22a42564c06b02e92b1e6e38dc30ada3712562c3590a412af624386549573021c5224ab38916338a558c47107561762557c2f9062d1b3636685a28583125c06a81bb036a38cc2aa85ab02ba035c1604aa985ca175a37dc6fb1ffd2a9679c8158954702cc6404a9d816a0c7254bc2e302b12a565ac8e5295271b4c3794a919c5206b2546c2ff1c9d2a267688d3c900b174c11082da84bf122c40241d383a6097a542c541042e08c2540cf391c8529fe23a85d8937f1b742ec465188ea0bc4328819881db03b44df46518dd238e2314c6510c5129ee71980a70f3929d671681aa94e719ac18d4a6b9c5a06ba4a6c2fb05fa2532534c1750369299e25c8f1294cb365c6c5856d1b2528761e6839c937f03ac013495d919628740b1895c920311b42ec48db8a822692434c47108ea24b22f8c5b70be1211e14a824490870a4c6a5484180960e7a41bc2fd05f2257240ac2fb1029209603a839a903706940d180471d85205e313831a8ce70a34339481585f226fa402c0db035d1f264ec80db12f11f1e3be8ce28f3b06d4719807101e51e4671683128f17012c19f4789879a35e23c3c1bb1502035239dc4970622001a386c5411a851c162af84d28dff0a1c0fc434788f60d1a36cc2f91c9d1b4e30483168d9738e409d859908011ac624481ae8ce70b9434786cb0dce0afc33946af8ca23ffa354c30d04f91a7e0b4848903591a7629f8ff88d37391423a86e92009166e2cd86ae830f0ddc0c34097812e2a52341c18f201d1a0617290128cff0dd4773465b807a3db232bc35f1d9519561848fea8c2f135c26f404389ca010a2f6c2e90cad001601580048bbf0e047b1458d823a3d922a6c05b1f1d00ee01d8f6e847b012c11e418d80be3bfa096c18d0259086e0df821a86930bb41a4425b860a096a0cac2f10329) (q (ReplayFast.packedGroup 6 0x2bd456a87ea961f0ca4196848109061f9404487f0960b0bc423a8a9f0d3a14fc21f8fbe95ab2c1456a8327094a129c59a8b331c952c161938d4e95eb2bd43e64af985fe0c5a57ac3b3064e0ca4573c529072d0eae1d58d5495c30ee43ea46cb8c3e1b743658ada8dd31ba43c643ed8c3e1b7456d83ed1c711946193832d08ee2b841fe859902761942570c327065a30b21f3c5cf091e392a1f2c3e507ce194256ac3271ab9210601f8840837713840dd4ac19b92103c6824abf80ae04141bf808c9577159c7368f431e692a9e69f8c43020632aa312c2ef0a8211a42ec452d8a5a35ec6b683651ac1177e2ef8ce9081a35a22efc40b081233da2cdc59b199a0f9466d459b87d20f9c6ac456b877228fa29dc4e1194914b62968d6f06d2357a296c37b06c6358a28ec03d066514661788e4f0f19144e1c38ee889eb12ac2fa44f197c2308c2048c048843093c070425584aa03821d0c10900b63dea0f6cf4b0841059e1d081c302ce13d4278851b03da07cc2898ba1174a174c2e7856d0ac22ea2289c1c302ce13d4278851b0ba6173c712857b0aea158460c43a187422ce227ac5d30ba20ca431243a1840a29b4712816703da174c2e884ff06da0e8419384f71d5e13d42e98ef50a2615d42a48c188a27174c2a48ba489eb0db427f805d1d910e8602e865707422f1c27a816703da2e442e885cf0af62efc2ba8bc315c21dda1d0c36d09fe01746f9416782ce2caa128c0490255059e0b3820514d9059e71281670c8639a41d085131c4a0e846548e2502ce159c35a8f9304a10e86712825106da059c2b386b50c8e183c10083a10a323c8c5d545199c4a059c323860f0ace1ad4128836d0742016c015857b0a321acc55f8049183514667128ed509ae30221d0c4f70ba216a41fc85c70a3a303a128c1670ace1ad4323860f0c8639a471282010742094428c451d8bbe2c12128c2511a390e861d085198a2614645c88b9d09e62eaa28ccca90c9a0e041bc85751bb9144e2e884f50b520f842e38bcd076313641bc8f0887430ecc28983a10a32171c1d845138a022b1434a43eb8af62f72128c2510afe2e52128cb9917a214545fb416780b63894100816707020de41b682508763309c03d8bec8743135c5fd8ac117c909465ce8eef1bb9059e712851302ce171c5e680310a39059e7128513157609440b38b5084a3016c1008e250a262cc435d860f00561ad47368eef1dae03841278bc315aa2a9c053825100c62c3c03883a1176631ec780840701f60204046802d15f10e862e985cf0ad509465e185d30b9e349c5e541679c4a144c55d86b71cd232a428081bd063e3c242cd82011c4a144c5988abb0d76183c0188167021e1adc734805b19523c241f58331005603841288eef0a760e841d8852c957732a4326451d89b2174427a85a907c20ccc730864c8a2708042898b308a3313dc2e885a907f22bd42ef8b9c8a27016c7128eef0a2633fc28e8e248a2738942808ed700b63bbc28986b50d76183c01585190a3b03841278ece8a3339b427b8ae715763e3408c80a7180a2f847808f2d00e22c7a289c05b1dde347427b83271c4a081c2e9845d05b2114c22581c30a3a144c28c8be1180a1acc2de8c1e8a3b347428e851516f5147668e8ac10a392dee68e80e1049e173c5bd4e25840e2d126f9cec91e9101ee2e985cf00f537765ea8bb9180a145468e4dc786d22a0a697c3791f292fde2ba8bf69a5734ac1af8369177134ae5ea83751765309e2ba8c268ad714542b54b958ae62e5428a8ba89a4f144c2b54d1d8ba617440e1832709ee134a68bc4ff0a022df267fc57f17ed2fc6600867917e132de5c08b9d1dae2b7a654c4d909ae2f1a2b4c50b031a15a40284ca5845634c200ac015074501860308f328f3b29fc3ce4a9f877214fc54f45178a1a145c10946238ab6188a317c3c501b618ba651c2fd090a32b2322c2ef0a822a7a317c48508d218ba0ddc22b0375185608d83ca8807063420186150c89326e027833a805700ac7924c85805e023263dc50b1d65316618881b4985f3ce470f46e185fe121c3708bb0985b11dc1fd4c2b989e0d746284c29891a3f62612c3bf078a218a0a9c01702a5116e16f828f0a82116a610c16106062dba60ec4771c61305e80a85490ba63c8260acadb0c6206b2609c5ed0c62073a132c29f04c9199e14786669823120c17282ff181b127c369c6d30d55301e172828f0a823f8c3334c03994a12825fec50f069d2fe6235881c87e3140c2d083f0812f3e9c04b486988d221a2021c03900852fd6174900c97e70b540008537059209225f7c0671de507ae03381ea97d701c47b04be785ca3f9a54fc469153d2f7e1718bde8c07120c301849c93830bfc17d82f913812f8e62c837118e126fe17289be81a7005400580d297bf2ba40cd4b9b890612144194b8f85fa073a5bbc2fd1d3d189628d84d2835f1214312861f1c561a8c0d78107093d219e5c78b77185e042463d442b8856219a585cb0b173630bc0878ca897b7115c22483fe97af0eb469c4bd389422f3e652831a9793007400780ce978b0eb46424bb583862ed25e0c08703092ef61bc8ddc90cf219c4054bbb82de106a5dac1c704892ec61728600885710c4215880e975f017432b486f88ce119443749dd885a277251bcbaf11a6109c51b4baf885a108c46a48318ffe) (ReplayFast.packedGroup 6 0x137c5c08cb7162e046c5f544df82ce10242838c7b00aa2d741958f9d15410d0e5ac81670b8207ec77684df14e22a3c53e84db09fa1d8c76a8a830d6a1024736834289bf3bb42a68b590b82059c5938b5516722d0426d86cf1de2137a3b1cdc714f915361c0836d17a9093627e824c81072cc45ac84f50e361d8c3ca80830a9a082c3da454d87020db40178bd500f630143de854d15be04741e547bd8c8617fc698856d0446153c60047b58ba62a0c1b4837514fa29e403d8a8b0ada2a1c27785488107140429086b70d6a1aec2ff85670c1e020c1058a6c8107016c01780e1190a0fdc12780fb01051e560fa8b2a8ec7171c3a247538bd62d123a2c16709b6135c5b847358c9a148427e8b8a89eb2d64229844b0b9e13d2395cb4f0aea2d12393c4c10a911c6e0b38b268c3309fc0b382128bd7172c5ac456b94c2156c4eb451d807a39a42ff851d0b4207321cbcef10d650cae08f8acc835f0bf4171846b0336187c0d7870084bf1bfc716825e86530a4c1e28cac817b004c06180bc864f2f5c640406d946e01b20f4cd8d195e32246a186191ac902261df856a80db28e451d842511ad006e2078d608027004c0f4832b0f7a01b43a2801b064e1d4a036c71b01121ef4036801b0bd61c9c193c4690a520ca419383970766304238dc59900361ef42348aa90dca1b9c34686090cc22b8424187b48cab0f141498bd280db1ef432a806d00361c6c2348293179e2b5232ac2ff08d20b9412cc65504b2180c35186dd0ae2176232ac46905fe120c3b145eb8e6a10b43fc45bb81d20c3410e829704f1133616f8316897f1254010406d80da004a196c48f0bd501b625f806d088a0cb439544bf8caa1114036c01b093201b422f84cd097e15442fa85ba8cab008400d87eb161a1a8471387f10caa1e52586c01b0fd611a4570cae1093d2be61718af8960b0a2c1848fd48c470c243114af5818e090a393c32b0e4d2b5624e87eb89061fc2312c6dd0c491f3e23683d5028e0fc2009c0130fd51c9e3e7842d0e4d2b063c88b8e804303a401045938b263ff254cc3a9074e32222ddc5bb1b2529a62a488468feb353c5e28d708733357c6b6840b19d5022623d8b0c804b0bf41718e48803702241cc8311092e009400d8a688f6f03a47a8479b85ca1a72044c399092e02223b1c2e5194d1d1e5c78e2d1df90e661cc872b8ec61cac17282eb0f351cae3a38a9f0e561eda3f2c46918411f8623582e319451f7623482e519451f6617287d589022a7a3e6c3b918491de65cb8c588e570bf423487dd0e56109c0b18b6e84f70c4413d474d8b9210023a3c4850ec51c561838c128def168466d46e982c2331a370c59b19a50cb6194802500360cb45dd46cb86c23112303c2eb0c0e140a313c627033119861728aae8ca3120c7f7462f81e63d422ddc53f0a821de22b0c5df19d914b65608db8898f123420d432b865614b41b484c7064e18bc6a9452d864e131c1948d4c898f0cac1ae8375065218bc6b1447d88f212b2195c32b042211f225ac27101e511f66bd832708fa0d7c6a8447d865235821f3cdaf06c236e21ccc49301110cae193832b07320d741b58c3c87330ca461f832b064e0ca41bb8d4c86570ca41938d511ac20d8462142418b761062036c1e90e9900861868e32802707a400984790e99004e01081e9095e01b4009832b07ce11f426684c706520c9c2558ebf072e158424685bf073209046ca87f10fca15dc37087bc87331334263856106520c9c1cc8d611ace133425f83290e9a1f942b785770bbe359469d84b50a9608ec0d1424186520c9c1cc84cd097e1d343f28409081e35fc676856f096a35f40d08241034511f619483271ada357c2558397091a16fc6bb84090fc90cae03687cc80431f540f4806d0026133425f85490a7e364c5a5832a8027133425f8013064e00840c78b330e8a11f41e380cd0e8e152454c83ad169111f622a844d095501b6194832708fa1944036852c8ca30ca459c835f0c5e2d12296c65106560ca4317852c86570cac19684a5094e1182328c47d065235ac1ae8d8288fb2b54194832708f907a63288327065235340f4862f1aa60da46a8465183d218bc328835d06be35ea328c1e9065218bc6b183751ac118be194862f0b9635aa317c62f06ba172c6c1462f864e172c6ae447d9a9a0d8c6a843ed8dd22b6a1f4c29306350f96183862e87c70a240fc43a588ea3efc3c641e987c61fac3e681e906520c9c1e383970b9612ba0f4c3e9074a2bd40f4847d07ca0fb223ecd6d094e360a0f4c013032e008406683a515ea11f41f281e90faa0e9405a83ad0f1a1b9430d82b10ded11f61f483ed87da1f620f4c32b065a07a464884a519250fb656e871487d30f8c32887ea81130ca4196808887c70f8c1d283e90d46187c36e8195075a1e321f4caf508ea127c23f8b0e87c72bd423a83e9093e11fc1f143e9874a0c9c35183ed0d961f621f1c329065a127c24084830fba02243f043a595ea2b5423a8327074a0f8c36586a307d21faa1f1c3e315ea2b5458287f487d32c3c24f43e387c20e9457a8ad508ea065c193847d163e2c3c24f86a30c3e1b7456d8e3907d22ee45db8e4a874b2bd423a818908fe2c7c24f86a10d46187c36e8adb032a38e43c68b3507c619841d287d4966b0c9c23f8af508ea2c7c24f86a30d962c1658287d8963f))) (q (ReplayFast.packedGroup 6 0x362c6a58d831aba08a432d46e995e60c5a226c191089917a61718ae915c9177617e82f90eb1158e09d8c1c8aa307140e3830d03d111be16f82e10ed911362e783111ca503c622680f10e61113656185630f450cfe19f8293051e1bf219fc70b05221dc2193c5e10ade127a0f4c0e904e503c6392814b0e3903363dc84cf0982004401184d1038603c423c87a1019a16a40ab81a305e615440f48327067e151c39081470efd0cfe39481470fad0c9e68f82ad1b1d07a666b8cdb0b422a0c2a3877e819b03c423c82e5019a3fc419f86f50e3207a477e87470cd20c9c38b433f81e23f74143c2870ef50c9e24685dc850f0a3c3fb831a81e303342608011004613440a883270b520a1c19f844d0e7e1e8c0a28ae508de187c7e280f10cd61e043d482891761113622681470ac7050c3a7444d8032008c66d85a10f4a17cc3bc816f0f621ba43b2433f8e0e1be438981430ded0c9e011801102a20c9c3d0874902861cb2193c4771fe22d3466f8cd90b96335426784c10ada152466b41e988f23fc419387070eae3f741728f3d03d21db2193c4791fe20b7c3878fdd0ef62b640f4c3b3051e1f443f6875f02b63f142ad879281e317cc3bc40cd819a07a407d8019004603c40ba84910032007c77b81b5061a03ca078c5f3064e1244078432789820044258847708f20c9a078c5f301e2158c0088023003e055c3df85e881e312ac26080110ece0cfc2e082c6819b07a42f984c100221cb406684b10f72113436887670ed20cfa066c7b903d217cc39680f101f611340088023003e0334067847905e6068c0ab85638b8e3f2a226c7510e6d0c9e011801102a21304268832681e307a42f98b4d01f6006400f80f1038a071c2b1876b1c423ed414e82c504f90c9e2d48287064e11323b5c023002205440f485f30bd2171c2004563899e13040e185630c2315241234563838a03ec00c801f01e207a42f98b4d04ee1ee426784c10a96158a0f4c0fb099e13040e281c70032007c0f4876b091e12440788b4d095e29947108fb50a960b1413e829d0f72219c308856290cf03ec00880190142219a308c1c503861842532c4af01f607a43b5848f08f23f1c264801109a2007c06782f314ca3e2476285b90b9929960f4847901f6004400f8fc7019e2b5425783cb00321324739852904160e6a3dfc6d703460bcc067476b88f23f1c0c78011004613447e181570dae0f7c0d182cb05e61a1e650846083d307a42488fc30ef2008c0088151050e11345618cde83d307a42f48477004600440a886870b922d3426784c10dc3152453245e9804600440a884c109a216a4143844d067e0c9a226c7bf0f4a1e8a0f4c1e9095d0c9e56186e0850f2b3439841e981f6006400f80f1091e3f0c26084d10b52173c07d84cf0992071400881c7003207240e1801f0a92033419f83cb06b23fc422685290b9a16dc739839b0416091c17a82db061e17a43dc876b03d20a1c19347798032008c248877895b33cf43af475d8d3a1d7256ac4cf09822b46179878f8a922ed22b1c011003e033c26784c9038a2e9c5b685631a862b44193c3270f1d1fee23b8ff08fef19ac36e82e50d3a1f423f5c7c916311ece17c82fb0f051e963a787eb0fed09ee2f9827a8ed3123400c802302de3f623b3c4c90032327a3a8c2df0ea21d9c3fd8ab30f651d4616f87470ed209943ac47378f321d5c3d282e50e8d11be5668ad50be61cdc2378b1d0f32189c3d447378e7e1d0c39b875105be2acc3a04ad5804600440a887a10b42130426883e10b523382566c725163a1c72561c145028e1cfa143c28715a12aae67e8cfb1b392a861148738951f0ba459b4a8b89262daa39cc76d0e42050c39c4a87845e347c1148d42845f08bc1168d1895071e7c2d087d69077150429f883a8efb0f14406427587722372076c27904ea03b20d6c77d035920e623980b517bd18ce1868e4683370bf417186ed0de21bcc30f86330c12066c41c80ff063129f609781a294eb0c343da40db81b629d23cac5f30f2929e6213849c94e3038c0094a379c662b4c1a347f987ba05ac20e47f185ca3f92313c2e30c4e2be215bc61f0dba0ada3f5c2ff0f7b0b7c5ad47b58922391c00981b48f2b11e47fd4777891e03da25ac073096919de018837300b619da3b1c0a7008e004a3a9ce33058a069233ac0570ce9163e03a835087e7163c1f985a8820b35dc659810518950b1e24682c68d0f1a1c7e147458a621cd605483a28027004c71a45a580261692382c0130e0903b600980ec868f004c1a3472b80261dda367c013201518660098e768bd7004c7f4454d80263ada284c0131d5d134e00984d2804f004c01345079d12130c1d144f59d1a002c7bb426380b6098c03244df80de3d1a1f8c1051d490fae1ea846d07e10d0e022833881bf04bc02080de8107150429f898680531d4c1a1808304fe059c2f5802900fe084a032c05b190900a604185eb005201ec3954029810613d401487631a560ecc33c83eb06d215ec5f88d2a8053020c1a184f50bd62d6468b816708a60b4422c85c70b821d1420c87350d6e1ad42ff85671cda01945478b8b16e6302c5f48ed70a123e747968aeb049e2b0c590811b14f600a2032c61908b2114c20c81670e6a1adc35a85ff0ace01945b28b7d1f3a3b5c5558ad9023e00fc03480a080cb39b42b3827f00ca) (q (ReplayFast.packedGroup 6 0x35a40848c4b00be356c04e8d890966042462580671ad2017c6ad809d03b9017e02f82111aed017e02f8cb30212312c0338d690aee36547d3838d0e2d084602f8cb30212312c0338d691ef207761608d89014715d46ca405f8212312c0338d6900de017c6bb857f080a362202fc1091896017c64580671ad201bc1c5832a80bf017c27381091896019c6b482291f6603fc05186350b2e159c1d48eef1aee0b046ca41098212356c10883a11b1204246ad84e7005e016c0338d69067a32cc7bc8d77021e1c2c33b81dd1b2a0e9c1118f191b210cf6081833c874304246ad80671ad215ec27085751b22093c5568d948213016c0338d69021236241d08eef1dae36546598fa709c70e0c259c57f1aed0e8601786430ace17fc38f8f9d0a760d64129cc8b0cca3642084c02f00b6019c6b4838502120e8465982530cea183430585ff0ace14ec0f08d91096619947ba8c8a8743019c6b48f791f4e35dc3858d94821336041be81091aed0cf6129833d0a7601446c8822309c20e846c444e180b60de407085670e3d0e8678c8d9504221c1a19ec63d0c1e19d4108c3771b0104260338d691ef20e24287827f013a13ac7c481251d1a002c2e583cf069e3fd419e406780ce0424625836b1b01042603381091ab60d746c04109886e1a9a033c6a700ce084462540678d4e142c033802f0a1a35dc2718c8b0aa204241d084e10e0e093c6c8873d1b29143601786a70a16019c324810f1b2a0194286860d0c1617fc2b3853b03c236441278f0489c700bc3538f891ab6139c38c86350a7634c42718d908e33142c03385671dde07840c68d95049e32cc07b8119014e03d478080711df51a9e0338d8909b61c7438c8c4b0afe15443538d768e33362438e87191aee1c847ce8f530c691c7638e8d888e433624353871d86d23602353cc8b0a16019c38e8c4b005e1c7c2b386a701c232cc1278119014e03cc0388cf715762fbc047471f805e136c3058635011a0a44698471d89b63d3408ac567022a3b5c659471984221c5e2bf8d888e17043c383c0651d5a2ad2381c18102fe33743b18cf68df7003c00581748bd70bbc1478b130bb1064e0c985eb17e5128e17f84831675066617186690cd638ac30f84a302fa066232ec2810cb900ae02d802a8b870a142e146f9892a1fe2173c4771f9501861b28060812f01d404b42c187163d02118c3010581075e1738230837b06f40eb465d85f61bea315c2df0cb9184616f8b608b870bbc5424551806a3eb215acef914e23d420cbc6d3093903e60cb80f90f720ad4144862b0e050ad6144827f0386071c15a87490b861e0a0cbc7b901f21be40cb8551099e13040e1827f1622184237cc4cf098209fc56887488dc326fc3354551838e070c13f82b50e9209fc0e182e30aa23bf43e4866a8aa315443af45e5861e0b6a2e1c2e30fd50ad61798af481f309fc37c4019856a06a40e28d37049e133c2648019003e159407c8d9704ba32d215ac24f099e13242b28d970ab61d7c06a87ec84571e4c15a8d9b0456155426784c10b861b8215ac30d038a34dc00c80230f5e0ad40b78cf8845708ac6cb822b038a34cc00c802304d60c3c18885e51b2a1c1c15a816f19e51c1e17b87ab0f060a2417283190cd61b7434e87ac84d703342fa422b8456179c5a6422b84d60b1426784c10f1e070c6918d4b099e13042a58d9304561be6021877084d7133c264826b0ac9165e01a85971a611bd61e38ebe8c770b8c17e84850fc20c640808a6a8c5f006400f862e8c730b8c617462b85260a2c3c24617953a2a5a2b1c7850ab61f1228ec7ab06021e120fcc27f05361f9c14a81f90f0a1c2c1f2875a83f314743aa82e503f219ac36e875c8a3b1c3c1e287dc88df133c39343bf85e211a461782ad16010bd617a8798856f0b8c2ee83170cd61b7430f8b230032008c0e1816f077e348c1ec82b70b823dca1dfc46b0cd619c430f86dd0d1a2fd40ca87330902127c558872885eb1d243cb879f05c62abc33586dd0d390a363a4828d0f422c742358731151e0be43d8428d819a1d243d38b1d0fe5089e2cc856281e339141478b1280c7004400f80cb0e821c24551876e8087071400880190046070c00f8063077e032c0a880f10b8e17042e58043042602841ac822719b633546648cdd18fa139431c8f86844f1ce414686f50e0e050c37c40f1804600440a881c31a46352c66f8aa11919010e6a38063004600440a88ccb01e20f8439c8b2f038634645968b3108de139415680430e7e18ec36185a31746162c17a8d43150e394c113819505ee18aa268ca87045e3222031c1c50022006401181c309a20efc19f8d4b1a4a351c68c85c10b9613946a482131a8202841ac86170d6e1ad428e85671a72018c5c28ce503d634ea1dfc3bf0def03343f343bf88de11a41df87210e2e2e0c37386090cce0bf417d86f70e3d1c5e2a38728845f08bc38c471385f20bec2ee85510f050efe26784c1038a070c2a587170426027c38983be8e3331fc1158c80877f1dbc3b98aaf08620efc60147178a521c5c0e185cb1a46352c6c1822b08621dca38bc5cb1b251c4e2a0828f1a851bde2a887228cb70a7c59244d1898213442d483e10022070c00f85c70b921bdc067865a8def07140e182130dee047c6c58d4b0afe35e237bc4c109a216a41f081c30cb73c541fc8d23191a) (ReplayFast.packedGroup 6 0x1364731402b9b0200bc6c485751b2a022c017802d007200cc1cd802b1a6a356c62580310a5e2ab41388cb30cea183473484f31e6e3662015c02d1ab600bc6c484d90c9a00e4625802d1ab600bc6c48d8100be34840e1805b0d6a1aec2b3860f1dae34bc0158cb30e06322a01cc02f1b1200b46ad80391a6a36042fd8033007a35dc1c58d69005e362401c8d350a02082c6a4802d1ab61ad401d8115006e322a01ec20b00a6352201cc02f1b12082c6a48033007213fc6b4838b096500e61058d49005a356c0178d8909b200e42ba857f1b2a35dc1608065007700b46ad802f1b12136435b8e6906660f8435a8e6d00660e2c6c08d6900763cb466e8cf701be04bc31f8d20807300b46ad803d00b100ce01980671ad200b46ad8049189600c40178d890d76183c03980391aed01ce0398c8b00ee352409083ca80ef1aec30786b50ace019c6b4802d1ab601246258031005e362433a8cb31f4e3b846ca851b04aa34d2039c02f1b1200b46ad8049189600c435b8e690d76183c0338d691a523cc46bb8cb31dc2146c69a805b011a03ec1e54067805a356c0248c4b005e2ebc6c44039957e32cc7d38038806700b46ad802f1b12136476a85211ad200bc6c485010065012602481fb1a6901860178d89005a195c6ad4049809234840168d5b005e36241018d4900c232cc26c8ed70ace1ad43264061809234841018d4900a618546bb4053805e1c5a024c02f1b12014c35b804880a700b46ad803d005e36242ff83f70446014c2a78d9080a700bc6c4802d1ab600f42ff83f71cd2150c1984049805a356c26c864c805f045c087402d805e312c0168d89009207fc69a4049805a36240178c4b041e08246a4805f1a4100b60168d21005e312c02983911aee01246b480670d6a39b40308cb3021234d40fb808e80cf00b469084db00a60d6402480659daa35a2016c02d0216014c1ac80491ad213fc6c0806519ee0e5c7964065805e312c03281f11a6901960178c4b00a600b409780651b32135c0358359009207ac6b4406587f218fa024c02f189602741c380531b1100be0248d89021e00bc01680491b1213ac0278f77067635a41c78d7700ca34d4285807303ba32ca032c04903fa3622024c02d00a60d640248d3500ce35a427f80b11b3236040328d21024e1acc0bf86b519ee39b403b832f0101019602481ef1a690126083805b00a60d6403f802d009234840328105070636046b480b11b323d7435941059aee0424082404980a60d641008d490056322c0248d91040215ec6a441078a02014c1ac81070059042e0588d98820f183c05886bb1e923662033c053070635dc0338038811f15fc6a4406780a60e0c6bb857f1a9209a4085405983e23482029c02d0c82366426b80531a42070c7c883e1040208140f78d811a92312c69a83810c9a15d435a86b90d7636542b38e8b0c1e3b5c0158cb319163e9c3b187030bbe10d2029c0671a6a07ec625802f03ea3524029802d1b02023c67b805902fe0b0c0dd8252811f04bc7fb807702ea12542fe83f51dda1062033c053005a19046cc84d716a6140402f8d490416312c017805b1b0219340f186b70d6a1aec2ff85670c1e0fdc0e681e1011e0a9c1558301042e05fc15c405380a634d402f8d490416312c1c08d8080a707ec625836d041900e62b98d94805b00b46a4806700a636240168d490146360401c8c4b0702337426d81070d7a34d2083c02d03ea3522051c50103ea34d2033c2011a4100e6016806680673bb469a402d805a014c6c480390146041a016c0331966014c0168d691b1208440f98206842312cc6c4402d9896084466e802d00a6362453b8d808423014c6c480a31a4215d46ca84f709aa08a2103c3831dc1028e0198cb300a6081c1088d911896017c69a8d89014635a41b6857f00ba35dc16185751916365405381190969028e02f8d351b12028c28d82711e09081e6c4808b0cf212ca019c0531b12081c0198c4b00730e442594033840e0d640198d2100a6362466e80390cea08f43068d910bfe13bc1fb82231cba028a11ec053042315ec6c44207806634840298d890422312c02b857b1b22199464582c3040e15d41b6800b1b2a19f46b44211808a081a106ceed1ad1081e2bd8e4d1b21022e2bd8d908067014c6c48cdd09ee022c019802d1916312c0f88d351dae191c34282071ad201846bb83911e1d022e0458c4b03e2022c62580531b1234d476b86470d0a081c6b480611aee0e4434a420780a6362426f81f38a2a028a045c0531b12337410886950116138c6b4408b8d2a0d6408184f70af6022c11e4053841a35240298d691f0a34d402f810f840e3482029c20d1a92014c6bb8263071e017c083c6951a41014e1068d4900a607fc69a805f04123482029ccdd041a35240298cb3020e07cc029820d076604a46258d4919ba043c6c041f386b20e4c625802d0cf6098a039c36707e1014e66e81f300e201a403a807319ee312c6b48d35005a014a0f9cd811d2635a408b8d210412312c0f98d3519ba0604016836b1e0d045e08b826383fa34d2087c10f06fa0604405423d9b2a08a678f8d90842306046c0405380a636020eec1091b12045e02f820d1a91042602f8d490212322c0538117047a042e2bc8d908213035c02f8b530212312c1bf810b0ae6098a084c05f00cf082c6a4405f80ce))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c0dec5f30daa352a01dc92b007624e205ec0bd0379002605e8008840702f425b4201817a198a0fbc0bd0d5905de05e8176839321d452586731355036e5188875038a036c2a7829d039217cc42141c985ca0a4c0e4866b0dba1a7438689a281b721d406d8add1495036e172887503ee0a4c06d848f0401036e172829301b608060e4866b0dba1a744e78a5504be25ba06dc5f303f2273c507896f05f60f8c0b080da83f30a4c17284710a7e3f443f8855505ee17ba0fbc931092221d423c82f3034a29ec188856b05ca0a4c7e88a4a809301243fa41f395ba29520f5c55b0a7e0ef4145815b0b0a0af415d8e3683c70c740ca41e182fe33e20efc4750bd907160e28a5e83971b745c181cb1d39077617282fb062619ac6038541042e116c0e5c43d03ad072637f8bb113bd071e234805e838b28c443a8293149611a429f87f105f228520e1c2fb13bd06be1758a9e821b0be44ad40ff835e18ec07f810d15fd0246144809107c506ee14482fb195906c60488bb0833b0b94144815a83271b842664175862202020a7c04b1d8902c62348328815312541ec847b031e02c471881a307fa06842d382c505960cd41f981b5015200ca058c49507b205340a781590d0600cc00f834d0161056624a83d908f6063c0d98e330ea600cc1688f2882a30bcc7eb40f385f2065a05ec7bb017a1fa43e983b901e5049e347828115ed045e179819e822b0394071801e804f009c78a410f8bea03ba05ec0bd0f75042e36e861f15b6089c71c41098052118205ec0bd0fa503b623a80ec820f0d3c1a884b900160cea039c2f31c4203040d180c900e503e62d083ee81e70c7c19180f2817b02f418f83230a7e11c4172869d0dc61a2c1d783b70f9503861718f390bd902f605e80f9078e12442a9802101c21eec083847913821cbc3a585e90fc5038607080f8820f1bd407cc0f90e2103ce172847101e503e63dd80f90fa504160b2862a81f30b94238831f06460ef4079c53f1f7e1a7205ec0bd0ec103b617f82e50c4e089c37440e1878e38f206fc4790955035614980cb88e214fc3f840bd8f7602f4257831f064235ac1c18d5c817b0bf40c585f301aa1fbc05e80ca81ab122c3f740cd8a7e1e32065c3250646110c3108be70c121bc45d885710bc102f623887d2816312547ec405785ca1b6455440498092015a051c01f02a2055c0608158813b0bcc0d240918ce21a343348e2705fe120c2348327005d023e2f9832c811b1b143638e270dba2bc2016c6cd03990046008802c80570044015408b8022064a040c011056901de008876280e7004453a406780221ed2032c011146d018e00880bc80270044009406180221c12021c011068d00ce00886ce804f004430c40238022134a00fc011004d00662db873a8023004400c8ad500861ee2008c7490f72004417180190386007c18c866b0f920a1a00fc01901f2088c02140118046006400882f90e26018c1498708802300640308011003e1dc43a187ab06060c143ad87c50f6e00cc19f80cb154501863d9851c8067006426784c10022070c00f87b70dfa0cfc065854b150e3202011c0330f56006411182f70022071c011830106060c143c2875b0f8a03b400c81c501f2352c69285e305660012019c0190e92088c0e180f90f9229ca00cc7b90032033401987e680b7338c7168e1c80331bdc02d846900321dec02fc5410bd5006600c84cf09920a5c2b28ad68067006413f85dd00c21d2401982e500bd0186171875f090a2a7c3e8405b8fda1ee45a6801900c2156c3968793052e016c3bd875f05c22acc3d740618f721fb406682ff04fe1f9c24185e10de618245d8405f86321dec02ec6250cd500ce237803280b707140e380e90d51016616784550bdd015e54c8c828067071c0e180c70065014e29f851880931fd454c83aa807b0f14322403988d23f3c2814019803209ac01c8295007a1ee43a480cd0c5e0bd414682b70fcd00f601c8019019a0bcc2fa844d03f100ee29f847105fe1fc200cc0390e1e00ec06680ef078a006414a878507ca1d6c01e8d9701aa158a01ec4cf0992159200cc1c31a462d645ab81c51a6e09fc0e48749003208ac72982350476323417a8d9303960efc31a82f90ace0c6c0ef866f0a0214147ed403b8072063c179801904562a5201cc03b0982133c2a580391b2500ee01d818f053a1304267854b0e1e09fc06685f50b9e0c3c72982dd007a1dc43e1854108d20f1471785550be21f042408644807b1dec01e82f90f5d00f62a085cf031e0c3c729827f05ba070c68f8b4706321fc433584690dba1e9c2ea81d7055a089466b819d191100ee38787490d361dea01cc5410ef500ce179824a805f11a43f8402d8b4a00ae23d86191c610016002802d1ab600bc6c483751b010016017802d007200cc1cf8039189600146b4805d00c100160158d49005e3624051802d1ab600bc6c484d91e7636040178d890072312c0158d49007632cc08e8075007a0124645800502fe060467b8cdd03ea04bc69a80e1049e03cc07a8081001a06c420a81570d063b6a024c02b1a9200e4625802f1b12099c04884211a6900f60168d5b005e29bc6c4403b9b0200bc6c4802d1ab600e462584d900760ec41f082390072312c0178d89005a356c02b867f19ba3cc46978c8b02fe011c7638cf6807700bc6c4802d1ab6) (q (ReplayFast.packedGroup 6 0x1284216802b1351049e35186ab0dba182434784cd1311013e17d88a10502151c0174049817e0394233800712fa01244e08033009e0464338868d093e128424189dc8233133433089b2809f22d4455820d115900ce2338033044a120c24f86ab0c12133433089e48093001c22f844b05e6031c0cf819106223bec7a88081003205ac026804f047a094c15a84c3023a152402440e58232119c09389c113b603944834127824e056449a82e5090618da0acc2fb08ce2a3c0ac849f090628020acc2e30da5049e17d8467024d046608c890702b6014a08cc1190031049e44288ed01cb0b8c2418c0c81870b8c55740bf91a202fc51280c3146a120c0f98995000e25f412f40c3817e2344189800705062172014c029015235e205fc46911a2289448d82f10d3a1b9430d85ed13d102c606280bf0161010e0a289ea80671254093815901ca038c0218027058a030c01981b4824f00ac46488bf11ce22842d0829f05e6031c7f982ae823315540ce40a9892a0f640ac868301ca0464013402b85ca049a014c495031e0f6423d80a9005211840ac80e301ca141c120802a82b311ec24a815901861d4a189c49506223d4477d8ad301c605ac0318027145e281432d89e884bf28bc4f4842d007106ce01981b2822b045412f428d800e0c4c42e8835051a0c7a189c3c5000e0c4c141432185222652141c28313850c4e24c8007053a0f341894283944a0a0c4ca431f907600ba18ec9af0ce6293a189c2931a790c162e0841e85eb0b940cb42cf8b821072153c467054d0b0e3778206815b087c05642bd808a01041fe41d183a2084a15dcd731a7a15d46b742b98972367a15bc52914390ad67dc824684570f6411542b38ab625ea155c38106ea315a153c3b90c450a3617c82fb107d0a2e1728a9e850f0f6420c80791dd509a617f82f912bd056e17c82fb137902c60198efa800f02c442e8007016220744268bf904d102c60588007123603fe56e8a2481630f14003828702b602c423580ff15ba25b2058c8fd090a0b7c17e80b082b70a1c0ad846b0526205c56e88dc82b70a1c003846905be056c49a848305fe0ca20adc2df0b6e1cec2aa829302b624a2143c00712220fa4335861f152e27ca134c85505f22a3c40642439ade19f47448d730972130c2b685491ae1083e3048bac82db0114726414f829e05b41af86ca82db358c1bc8c3e829f35346a9836d18790346068881f101e050c4274117877221b2051c5cf043a179204ec53f1705001e10780a3000e05b41074007813a001c24c83cd029e04bc11b8286800f0284223811705e6067c04e886f041e16dc0ae8493031e106403c8207026a21740a7834b0486360c134800705ee2dbc41742698b9e179c4028d1a848720c41728485035b0bf40d6423d8972090a08bc20f02d6126408b823d079a0a2a11ec09d029f10ac0a74117847a045a121c4bd09760a9468d423580e239ea0a7c49907a2053a0c3c25d1a59053e3e68d6c813b083c04e80a3951616dc24983d9083201e423d834505e602840a680a281430bcc0d1409d841e16dc24982f3093202740a78243079235b40b68235033e068c66880c91f42111c6a78419030e01e40508c40846b124c11a80791cf508d6115841882db16dc249816c829f083c2db84930b9e0bcc0c7816d1d3209a40cf81a30192111c20c8079040e3aec09a828d029e1e2c1c38f770b9a2c2c11a83c50bce35c46b7856d1ae50a362db8005078a14a46b68d4f19a209346b74269892616dc0b6812f046e124c2db816d025e2b9c03c816e82db08ac20e409d841e16dc249873b051a09a411e816d0cfa0272134c269083d0a3610782f31df608f4146819e84a73c5c1298564851b083c2db8499079a1be4145c2370b6e1be4143c529073e01040ab426b847a027604e841884d31cec7d3813c84b302ac1d14229890a25b2107c20f04520964430887110d60b941da8811086212843558609155e215a12cc229041e11a4134825910ca10c4406425985ca0bfc12c42698452083c24c885910b60ed44048431079235b2114c20f045209a4430881105ca02a45cd883305fa06b40b0885684d308a41a2847b041e0bcc14386ef0346028c1a6826b083e057442e8269105d09ae2d5826a850f02a4114426b90ba0bfc32886f30c12198426688488453083c114880d085a21ca134c2ff09060b940d64229893208a2133c4471ee50276223809c84c70bfc266425f82da00cc2a680ac847b030411e42559c1631bc0bf8d108047148c2928022844b08945004253854a2012127c4b90b51090e1e083bb147d08f60648032847700741ee8fbc84730b7c55742078182081a115c2f3088e0f7404e81a30192055a114c5f51b05089e0378b62841f12641e2820e844b286432d8a5c8423087414a8242841f17d43c4420d8b42015a00bc0170016055a103c0c9003d01862da80608403051c0c141d38ab6085c0e986da83f302342c241c385fe070a0f9c469093e399c34741c9890a25da01dc03b11d107162368b82807700ec0e48a3081b713742d186c3040100ee518803b038a036c43a81f9052607ca0fcc2ff05fa25fa06dc0db10e907ce17283190cd61b7434e8a4a81b7123c2f980da821b0bf408640db83f2292a01dc1c501b601cc518820710ea0a4c01d81f305fe2a94525407388f201ca103c875040b) (ReplayFast.packedGroup 6 0x3bec010815d0362176c014800700ae12042138a25010202c202bc7db141e27d451489a3139e11a4180868100ae184414085450a7a16740ec81770c55018e2348029033207b435186ab0c3e1824031866104d106660038029141e24ac4fa8bf50c3e19ac3308a28832f001c0148253084e098c0cc81b9032d0a0e0b2816312ad098e4f187e512a1065e213848105be11a40cb419983322582129ca0f12de27d41758161090a06b4514424d9452279c0ad8a26849311a40f6424197922c240b841b1805206c45274229800e292a0d8c469000e00a452581ed0d42389c12d86a30dba109c50182ff03622e0c2b8860281cb18241314063855e2462027c0e5123500be0b2816312a900a60038029009e018c3ec8497007600840174063809e001c233822900c507b62408a78839307b441a402f805e275a031c1c90515013e003806301f600ec027849900c603ec08a83cd084e0eec6b6420182ca058c413406380ca018c027c4670902109c027849c80cb001c51840638052119c003806305e628c42408427093a1a9420b824110a2212c0b28c21040220a442f8311092e0192120c4670902109c24e86a30dba08ec5028c21167e253a11dc0c705e63bec4be86fb0481018e0318a3084431b7459f40298442001c530802908ce08a62408427049a1272110c483051600a2027c6a30dba013a0e3c481035d00a651a8467000e120c1dc8a31084e126c3508e270051018e2338481084e088424e405d84b626f2027c68f132900a612d8a04800f018c46e8063056200a4003805d05f2013a02ec1c7131d00a6158805d00c600a425f82490be20b942ae8229037208ec2348252847716dc24985cf031e11ec11d4249849200a425f82b100c60a0c4d382e1057d0a0e03182b104920a0c03182b1005212fc5068ab312d9094e1298196857f0a344b98a13090a1f1a146c2ff05fa25ca124c029097e00a402e82b100c6087406382f3052e092429b81b90d010a0e17082df130d06e617c82fd12ad06662348c2114050176031892900c6017400382bf0561017601480630562066418680e90372057416182f5051a240c02e828285eb245410e829704e60754308890e858700a40cc82b100c60b0c15fc2bf05f2283215fc46b057d0b0e18680e90372057410e829704e607544f9861114190afe603899e83330ac4031892912da0b8c235848505fa06640cb42b180c62892157c5ed13cd0a3617082e312050a0e557898f051e0c6a134c9e317ea245212bc257100d08ce2a1828f022d064e17c80d480c7064c0318495004200a208bc2e112ba0afc1194063822e018c449425f83e204920c9c3b90325093635186dd0139045e031827500c6045a0c9c0070932064a112c8110ce622a208bc467090a127c3558609175a2342031c063000e126408b83bb03270f342a7853f1ae1045e03181170932018c1e680070a9e20ec6b840b9902602e4411406380c6119c014824d04be09a411285f112b2157413582f9032509ae17980c7052e39442a482f3043a031c5bc423b95160a1c11d816e832725042a3819312a509a623386a30dba027412fc963049b12141ab86ab0c12093417e84cd090a1a847158ce313c90936242825f0d41088648d86a30dba0332031c02904d209ac03182250be216dc2aa800506ae10fc47e822107721b8c372861b0a7e12843028e1f0b0209341d24225844a0d5a031c06306ad09ae13486a30dba0882134c48506ae119c35186dd013a033448d425f9c56338c502419985c6066477e425785f2199a129c42d149108ce1a480b904650906763819e846302dc47b4225890625ea110c0cd11f9061e65581871afd087e0698124841b02d405b8904833311ac0cc41ed85260c820cec2f30585045e1e2811682b710943e7412785fa09a208ac0070075038e188823081230b8c374408986ea07b2040c2fb05f226ea014c0290112049c048808113962374071896c816311a417a4091824e024401483c510d902460938081005202c44e58091149d02c624a8191003216dc18886f904ea272c17d846905120f8c603866b133e187c05889291df60bcc135834b04a502c62348c07133e02c458085990b6e1be431c82b1027629242008bdb15160cd408a415985f60bfc4e94127877200a208cc14318290206040802881cb0d244ca408187722892014c081005212140728469093e1a843518e2b0dba046412b879b137504662428469093e1a8c36e879b11610396014808108d2121424f86ab0c120f8a071c4850512016c5064029805225b40148949010200be14482fb0a7e00ba05fc21f04420e8a040c4690052018c24f86a11c5623445028ce312c5018e24289628067119c23288de805302fc014803300c6274c23482ff0906127c3558609099a26d2031c2fb149e120c234849f0d56182426689f2806700a44e58029017e0bec019804f933e01262348c0680670c442e78029017e064400380b111ba00cc1798efb033e00640b58081047a013414d82b480670bec2348929151e27ca014c0bf01ca012402780291302276c24181f28053119c01480e3093e120c18e887880530bec0148032809f012405f804f13021a3c373860902b60462027c049017e039402780630519038e35186ab0dba182434786ff1079018e17d8311092a3bec7a88ad302d6038c0318027024e))) (q (ReplayFast.packedGroup 6 0x2410d81f701ba0a242ac81da8387001c49941bb93963f144b6405d957a01720dac0751ea9006e2ef801b000903be00380ee8363001c55c89fe82ef092413181b102ee0dcc6f041b186fe2ef20d7c0071489066617c81698b42116a0a3c00713fd04f62a0853f134104ee77b81b5058a206a08ac00714b503e600389ac81e7001c50b40f1800e25e2036c5410a7e264a032c00713b100f600388768057001c53140299466001e189802b005200f4003803a807b1204032806d035e00f444f406d80522032032c065022a00a423484810652127c3558609047204ea032c02b000e00ec2408029035e233a021c0f3008601260a18147123900e67748351006701d4092402b805223440158485005200cc14588bc806700a4015848505be00cc0b488c7005612140d74033835e08a2015c029112600e40158021088a117c23f87b7005209d415282bf03e608c424f402b80520c4c0328029062600e400382df00560a94161827503320bec656823b036100ae01483130072001c019802b00da23ca015c4990bea00a415282df000e12040cc82fb0362352c653802b009100ce01c897d006500e60148893000e00a407c8039117621f445e88c105c61f5201cc02900ca001c014803901e2221c119822881e300e4014813d038e03c444f413d890200a40d78882807303a418680070052087414b827303aa00e409e82c302ba184409dc1af118d00e62dd8555007103e6189802901f2019646781c700c903e616f8325000e00a4161827501f200a409d8199835e22c209dc32f093d03e60dd887a80db001c01488b7054e08a201cc029110a128c476402b92fa066413f8029038600e4036802b115222740f6889a80db239446781ed118d00e6014806d117100ce014800711d20c4c09d802911ba001c01482c30066072c01c88b31142239c46881e307aa0ea407c41cb80520bd201cc0391962228a09dc02902a204ec12d88e680db00a403688b0833300a413088ae80db001c01488af11320664036868e8387001c01488b711aa229411481c3042e151c14081ca8663156c51a432f85f60ba4369432b8ab6270a073c6dd0f350256073809486531df402b427584ea015a183c2fd060d00ce0198056864b00a419242a588d2015a09cc139054900b6272802c81f303e434742b385662522183c30b060e271a027c04f144907b616f81ec864f0bec17f890a84b7108c1f542318d421a8c71386dd04b60c9a0d6c23111f624fa0b4c16903590c9e463868f1135025604a81e500f90c962358467110508ce11988a483e700a4454802903e6239218ec3671bed01b672a865080931264036831d0846109c17f804886472b1c19185710aea3832191ce150af6383a190cde7081e342a18fc4bd097216e217ac42311cd012602488a284c3233c17a88d88373150417781b883b7076c13042a58b2a0a9217ac89d061206c417a431d884e108c4784313805222fa17ac4830ab6150c36442eb813204aa161c48111d10afe00388e885630bf45604011892617c42db855f050e0042070c47501c10abe1758a2a85570bf413dc475180d0926131824884d304747a8426384c60aac0bb426386de0dec1be8c5a84af35f4623818119ad088614d822084a7334c663817f186109366368b9306d23182124cbe318d5088614c8220844b3c5c53385a8844309fc1128221149908964c689f7137200ac4f6422194660c6c110866a841f0a6c2a740bf817e11820d9c4950365072e17281cb0e0107b617f8b8683830bf43f841bf837e070432f41e38a8e1a3c35786e283b3124477d831104f61e72071cea10cd2194c32c80e283070ef40c141b98ab6164a0d8c289050a22720ccc8ad0b6222da0cbc47707fd064e5498fee83072c1421c868882ef377c704837718d9052e7448ee116d103ce44088d3029622ea066c5151dda09da031c0b501ae078a02bc8eb11ba015c46880cd05ca1a74373860907c603b407988ad00c62232079cfc5155e223a076c20f0dcd033646e80cd05ca1a74373860907c603b40bb818301e6200c0c988ac830720040c9889a82ef19cc12b40f385ca1a7437386090dca186c29f847100e603cc3f882f9100e2a5c43f40f385ca0a4c557880681db1ffc0c9888e819b0b9434e86e70c120f8c17e80d51006201c36d8e2b0d3e21d4058c5f32001023e2db808e80af015c05888f511b22394172869d0dce18241f188b9019a0bf444b8fc500e60892066c47101aa301c4088fdd115102c6468808111b90276727869c80af237402b809d11ea236444588cd05f20354239853f10221fc47e2828911710276058809d0a7e0bfc06a85190ff902c602b84710a7e02c444488811f8a0bfc3f8828910f502c606686e70c1202c446288cb07c63f1445640b1819a1b9c30488d100c708e41f188c31f8a22aa02bc06300ad02764048add1101018e03188d1010311c41728a8d0139018e46c888b024e014a02bc8e3119e239444188c711222b2c47088bd163a03b446f4029800e015c031803b084e1204014808113c6279c23482e501e5020601d84270102059405882390ce21a3412440b18076109c240849908d2093442d82eb03da11ec35086a30d4a1a4436e84170bae06145e081830b3201fc510813b0a520ffc1e9841106822872040ca030caa214a02bc1b1000e065c24b80630476) (q (ReplayFast.packedGroup 6 0xa7c03240e986821ef415240658cd206440ed405384ea014c0f94011800e17c42ae80190022019413580e9028e0d1c08a824902d20b0a08ac65b022903a6131833f05d6066412d406581d20a02008c5f10aba124c2db8eeb050e3a040084007800e01920d8c66b0dba06c2003c0290512006400380cb066908f61448064847710bc00442298a5a102c2048d0884370cc4689840f1c21006e00d8560842b340c296840d1b7d08166878df7081a38020a8c48d02a1021e043800883ab12c436841bd826604dc0f4415382a607a2055c745074602ac09241778566058c2b540ad82ee0e7c004401f88ae0f74056801e806300c426c83790ee906be0b9826f1a0d06b67378f2704e505d60a18145131505ae1ce816b0011053e7e28018827f0984153817503a904b60a780098012288a071cb4316cd00961ec8c16801304b44e481af035a1e540048223004a06a409f8924804b038c523896b035e00241118fc51c8206f2004c1ad001224943ca81ae80130814012800915ba25a2012c1ad001203ec10a803b004a19a4715869f1415085605881ae801306b410281af001208544158fdd12790856004899b05ca3bf40d78fdd10160bf43348e2b039e02c401d4009801219ac3308a0a801324941028189042a086c17e800884371b743cd89f0842b1b743cd8968840b08140d78fc501c608544354205835a08140d742158be63f147e941ad948e038e0718a3f05fe0352071c0e305fe218c04ec2e50139038e07181ad05c6282c559805681c7038c4b541ad835e24947ee80e312d6266c0d68a3e81230bfc17287bd012106b617e8471180d02e60d680b9105907a60bd805683271144256415f82c203ca096ca0b060204b451f413f92d60aac4cd412d8512032a06dc15f054204fc1eb812c812302442f48afd032614642c4852b0b5e036a0f1c48b00b5074e77d80711ea106ae0d5826105c607ca0d5c2df05d208a20c8c3030316197c10a81aa82eb099418940cd819a0d4a0b5c24d06fa0c741bf8c628093094c1418a0e8087010c024890c82a33cfc25640e984c20afc32d8312816b181c59f82f4809b15040e985d88043289c05a891c803300642a7834b044200840ba8d428033008416e829b0322173c18880e91df608ec17980c7009a05ac15a823d003103a602b8021005221a40f180e906ce14fc14483a0809b01340a841e385ca21a40f1821b05120bec29f8fe481d311d417285d907da1b9c0a1860907c626da010c39301f21edc014830d01d20a6c2dd8021043a395c72c81e90e56070c23a834904be02bc5ef425f8536097c123439384461edc1c943a1902e09d21bfc37d06ca31c21bec24d063a0dec1b18c64863b0dfc1be831c849b09345c9838106d637d21abcd8718923d9c6b343459afe31240bf8cf2867b111c7b843318812102c68a4253850605844b7417d85fa0cc20bdc25302fa05ec0c08cec82fb310c0be8c3286630b94540432b949e156c4e5428586560cc44e340bf85aa02fa0c9c2ff0325055e1ec83dd02ad08c6144834503c61ef44db4175850a08c4144833c809b01340ba42dd86ae03dc16e4285850a0a3c0f042dd8bea365a16dce050af637fa0ddc1bb1856314a0ddc3e706ee0dac6d641358b2204d46dc83811b7504d61b5836d1b85038e5118a0b035e02a414481bb1df612441888ad30b9e3f140c885f30bde1e1c5cb8535026a0b6c16e80e28377015c1d08a23037606bc054855b05f60a2417283150cd2389c2f08439062a19ac36e879b1fca15044cc43a1835e3f7451180a905f60a241d082e5062a19ac36e879b12450e8651181af01520bec14482e30bd20c543378605035e12441d0855314850e8651181bb035e02a42ad82890766161429f8a3e837706bc0548a2305f606ec7ee89270a3214fc52041bb933a288c520847100bd0086010844508bd02a61d283a101523f140d483a713ae06ec3cd86db1c4e01721d3cfc513b50e861d084910be63f0a1d0c3a7074102a67e289c3074e3f144de8fc507520eac4ea8fc50152241a1d5cfc5018619ac08589d487533b744ea43a780ae3f144de865b136d0e967e289c287433f144ea439785fa1e4435843938a9e17d41a58d92827304e4230438f8a7e267a07ecc47191203f4657438d8a82240a1c3c53f0a8224fa1b9c0ef00790d9e29f81ec800f001c4a64357800e2ca2110c0070441015e0038056821f001c087426f800e09ba1a5c00711b50d260038a1e868f001c41b4345800e20521a0c00711290cfe00388a6867b001c4c14335800e2932199c0070fbd0cbe00384328653001c48b4325800e2842189c00714110bd60038a5285d7001c47742c3800e286a15fc00714710aa60038a5e854f001c51d42a5800e23fa14bc00712e10a2e00389668503001c46b4275800e27da131c0071185098600389ec84b7001c4654249800e264211cc007128908ce00389a48463001c4cb4229800e247a10dc007125907ce003891283db001c4e841e3800e24220f0c0071389076e00388ea83ab001c51e41cb800e295a0e3cb1b17fe102c5ec406980d220920a4cc4d03c2360a0a0c29b05d503761718f3915c901862f9806101770c3c7d4406180c2388a052c0070785002623a82e516ee2f7c04885190cd219ac2ce859f0a7214fc32981bf0c3e2b6c0a081490552197c05280bb0c26) (ReplayFast.packedGroup 6 0xb040ff811b022e134408e8108828b0b0404f8120824700b4095412182460b7c09081ab1bb1048e6f18e0d02a237e208ecd550282359208ccdb71b8205046e54037875a08b401b8402822f36cc6de81411b8904266f18da11bf233042b48da881bb03746218d5102d2358206ec283001206b46a640cb858636e205dc48d082601b423e821e80db129c084404f865a02ec533404392ca0584503402d80da010c016811d053609fc027894305fa032c4d1404f808600b44fe827f00da010c016811d009e077414c894a809f09fc036831b0cd60bf40c586690536013c17283e1005a153c0fb8d931afa17042e585c7037e00146c28d8f0b12075c10c80dd09fa135c10186970449037607781151ae2048c623404f80da04740168043009e0a6c13f810d022e0374065892a81bb010c08e802d021a015c13f80dc822f26c449b811714a101b601680431461013e027822108f23fc4021802d00ae047414c809f01ee15ac0b98344809f0884016804308f23fc452c805704760a6407b856b1afd010e110814508c611e423b8043044211e4231829b00da0aa42ec86e50c36013a036c22108ee11e42318057023a09fc172806d12ea1764372861b15c623f2036c4630381010e02b811d053609fc1c381f300da010c08c4145853607dc110848d0956048c1e3829b0a9e35f46238115001206b46c28d5509ea359209eca4f05a625b208cc11d053609fc4ba813d0381010e0a2817c805b015c01681630912101c13f82e10532083c021830702320a14548411980ae0abc08c89208087015c08e82dd02e605540218cc6841f09fc02b802d05c2083c03682210f2a0a6413f8057005a0b8414280f71b190b865c782e51c5619a45cf42af80ae0a6c486898513de0bb416e89e113d6338c3188ae2805b047414d827f055e0e1c17085db05fe00b423887f085c30abc02b811d05360b8449d894702b60b744ba42e1823a0b844ba805f88da017a170c11d12f60b763fd8220855f04744b142a3825a393413d429f9bca376c0d68c5e84f709ec14f81ab036231ca14fcc67022a37e213dcc771c1a06b46fe42758b9602b2134cc4d1aba05a46b54217842e31cc62e820518ed085e10b8de3022a37a210bc21b001238320fbc541071d061e0c38c6718e6050462e4187830e378c0d68dd8830f00240b48df882430b7c6f4411d8442047471e8057023a0884248855303ee04840a780f701520bec14d827f1e7a153c17283191b1a19ac0f9861f15ca04f2090c11d03ee02a4110829b0ab626bc0908f3d1269048617d827a823b02a40fb82fb029e0a6c13f812104d20474195855b135e257449a411d844204741e38ef7029e09a407b81230152312410b8d671dda3e040c381151b0d085e0d68d7e83ef07dc134821683ef07dc10bc14f050a03dc14d854f00da36320fbce3d044107ce4828543071901b614d806c82eb05d448241e1988606ac61f41cd988a0abc621408d84ea129c14f808c83770b740dd8d53026a358a0ddc1f303323532029c1c308ea2a3c0294185850207841308715054d021e0dd8087030900d6147854105f2199c33786050b060b8433586dd0baa193c3f8843d087619a432e81dd042e170c01a865f09ca0a8c0e6863503ee155c34c42df840a05046fe415f8032057c0784131899604c440242dd9abe353c0a88d6e8587314c0b48dae856b06b40a08c4e84a7094c126c24d02a208146dc42b3858a3c42158c3db07fd05e61588179081a103c65e417982f23262158ccbf1986102c64e42af840a30f2141cc3f028230f20dcc2930051037e022833b09720d4a046cd53050635ea026cee90b1e04a2016c02d0532272a016c02d009a28b417d808d125e09fc0dc408d8442124409080de809b00b4184855b009a02345124121844211e42488121023a1d4a046c221092209fc172808d0b0a0ecc06f404d853609fc157899312320bb423a804d14050abe184827f125206e623a87f0805b293c4b6829b133e09fc10b855b1ffa1bb436e864f03160c2417781b9055e170c35f85f70baa11b401a858b00590aae2468477095a171c60e41178a86045a154c2f105de2412152c2a9056203c2150c5c1095909961328d631af605046a9429f853e07cc1028d6c853f35440778d4e850700446b742759b0635741028d8a84cb09940d582051a9909966b081511aa1098e6bd840d19dd097e06a892884b711dc5af41938892064a129cdb11b7605046e1424d9b5e06ac6d642438642375a112c359065d00261bb800884370de4004420586ea00220f9c371001106ee214800883630db400441ad86d600220d5c369001106661b2800883230d8c004416986c200220a8c35f001105061ae8008826b0d6c004411587020022077c37b001103a610d8204818b3a1c0d640bf85ae02fa058c0c5028102a6054801881170a6c04540a588f21bac02086d681273ba45fe80ac811f13ac64d4065801206ec2888134800f001c058808f0be616dc7fa8fc71c7a054413380791d1a08942e6401186de0022003c01107b2001c01e80ef0b8e172c24985b708320a1c002803d0bb601941e780a5048501961f0803d080e0d6476883cd1aea35b46b78589065e13f434980930b6500460148007007a0a4c0d8831a800f00440d58007061e00641108029028e0d1c18b80e900ca096c3de832880cb)))) (q (q (ReplayFast.packedGroup 6 0x2ce2f98018815712bc00c40a3895a0062045c4ab0031020e254801880fb129c00c407b894a006203ac479003100460088d5f0282353a008c19100223532034c0691abe03bc6b14069832206ac6b7406780ce36bc10d8c5280cf04541028c4e80c314c40554051805a0b0406f8db30ada36d2020c1b5025100ae6c28c87075a354a011c01908a6112c256845d05b2116403683c7004601040d181a5008e206c5848bc900560a740e48b30805700641688e4708ba0b6422c8453089612b403683c70ba60b5c2e885cf005607d413e85c100f600c4030402b84e609e472b8508804701040158019089601040d181a5008e03040a2845d05b2116422984ad00da0f1c00c8453089612b42e08057008e008c10580511d8e39ec143817280a30064229844b095a173c07b8459059e0d140bb8b068047173c2e085d10ba6008c07a80f70446011c0b382d705b2114c2258459048a0ae460b878b1d8e005c1678e7d007639cc0e384f109f60142030c16f0035010600c845d05b21164229844b095a015c03683c702ce0b5c034804100c22bb40718155182e092c0598a9a80c32d040c08a6c8083006422e82d908b2114c22584ad00ae01b41e385d107160e440208aef00c2019c2768b410e362bb45a8859b055a27ea033c16705ae082c12240618a9e2d2c04181f302862bb2020c01900ae114c225816705ae0b64168845901c6055458a8041182e007409780f30496019c01d806101720e1c55b40698032117416c845908a6112c256806d078e01a42e38aed07fe0342034c16705ae0b64229844b08b2038c0aa8c17049620ec5a5401b803600ea030c163160d01561038052806300642468e7b018d00ae00c8e210062079c030805500d201d42dc84cb063e0bcc01581f114d101d600c82f308f2063c2e7848f0272028a015c01903ca081c0f382f308f207bc0fe85bd108e00ac3c5814d056101a601882f300d2014a030c06100a901a63a281ef108d018600c848d08f20a8202ac05500a60064246803103ca0bcc0398479040e0f74581841c80ab00c40f282f303f607bc0fe8211108e06743c58e6f00b500c600c82f308f2068c00c847900623f7c7ee829501160bcc03981a5095e1b4402b80c10b9605ac05682130d8208fc03a805504ed00c600c8fdd052a022c179807308f20314294821300ae059c0d280c100623e6c36083f50706018411a8c290076006c2e0814880c300640398479031e01f413b81731f320362018c01901163f7414a852904260bcc23c81a5047e059c0e8806100ae01cc0c7803100d209dc7cc805501b312342304055807605cc02a80d91eae0012034c0691d7501561008ce519de15ec678403180323f74294821305e611e40d2823f00ae113c0de822b095a081c01d81730b8201540348005007a036410080db19ca098c018857b1a19036e61c8c350af630da06ccaa70206103461940c782ae1072062c0191fba0f2a045c29500320bcc7ee821d00e611e40d28afb04e60c3c00c80c500e63f741798479034a2bec13b806f00323f74062808b00763d5c00d406f80de3d52062c01901163f7423c848d012a01040ab841b044e1b4204ac01905e63f82045c01905e601cc23c8a7d159d014601d817302c203a4555817909b62b1435b86b50bfe159c028818d0486369c2068d0080b70e6c09640539c42006201ec4fd04c500ae0158355025900ae739839a8033006401540358a2a00a60198e88803300a406c821d000e00d401e802d061e03140ed801902e6025404580c700b6170400d82a7021a014a063c30f005200d401e82f3018e09ac098819e81b3001c070823d01b600d401480d90079036e0ed8019038608c423a80da81c300640b9826f006a00f40168ce480b7076c01a80e1007900ce016806f006500a60148035007a039c07c801900b600b42a0854f035d03e6003802a80b7039c0ed80190472092473c805a81cf0a3c07c40e182be33e2065c0cb01c20ad46d640e181960ad40048c5081b7061414540d992fa0a040ad82a6817b00b41288212816b00b4287814a805700a40ed82e50056006601a80190079012e01680990095026e006800b007e009a043c027007e0674067403583b600d40d4809a806b00a41f4866b0dba051c01a8087167e0c92043c0fb06e617d40dc83e90cde1814149817d0076041408785ab06961cec2aa8ed10b0900d61f4866b0dba03ec0be803b006a05943cd8324806b0fa433580fb02fa00ec0a380db0dba19a47138293010e039c19282970666062c0f682f9020a18442d585ad0e76155407080b5006a11ec11982f3034e02bc76883e90cde181430e82930b0a161c2fc81130a72135406c80850179039e1f480e70cd5043e07d8295079a2a2204dc0fb0135021e07d8087013706e40874087810e3bec087408781f605f401d815d013604bc31481cb027e0fa43368417056e021a0e5c17d0df629fc0098f50820701fc553817f192e040c67241b9807a06e40ed802905ca001c15240f387ba131a025c04b025502ce106899f016624a2078c007007500ae015802901e62acc07841c19b8205446db418b83da2af40e540e1838603840a3415b857e056c130417d800e043a0b0c2290429051623c82d10596019c0d1413b88f2124409d4117835a06ac0a08c3b1a8210dc69c4109828a00b408f83950412) (q (ReplayFast.packedGroup 6 0x35b2004c009086e000a005c00300120d0c00080de80070024000804b0246002c0018da302d5002e0688fa0801300040088001016a00040dd808d00070004016808b01b20132000c00901a2007c05c802d0002046c0018eed1ece00a40198039019a0b047e084f909720ae406c83d91dd60af40ad809906760064005802b0655002e6e78c951bd633146d580371c2d000e0008003086e00b433c80b900160c8c5ba81770356396a005c00301720004022833b01b60022001c0b904ca172c0284001803e02e40168125002a000c00580cb04d2000402c400b8012007c05c802d005200e404b84c304b202fa001c015017200b400184b909d613bc01480248007005401680090172326c19d800d0016000c2839003029a2f6c2e28024800702e464d8009003e00b419d800b0006003c05f8107006a07a40688171018a172c051403583d2005400480d1017200b40b880c501460004012c02500ce09ea00ac0090172005401a852700c21d3201ac035003e00b409280b9009e00d401680b914ce016c34a833b0a2e002c0694015806a02e400a806514ce326c02d4065806a005400f802d024a02e4027c27104261a5402d4015806a02e404780dc801302e4004804f003e00b4032818f00ea038c07c8b7f0a66005408d81ff014a0acc099810d0125005602780350172002400a833700d901960aa804f006a02e40048015066e0194036c5cb04d101960278057006a02e400480151e3e0cdc00f802d02120824123822f02ea3334667814119a5013e05c804f002a0cdc00082b90052014605c8d6b1b0605046ae404f8012013c004851f0172005419b805100b201fc03283570ae23592032c0650ae2355c0a08d7e80cb04746be4059830e15c40584051817200b469d8117005a34fa027c01f005a3d9c7bc8124801302e402c8eed00a2013c00a8337003e00b40328dcd191e36c401480091b4a370c1d68515023602ec6e780cd00ae097411d89cc80cb0164028804f006a396a02cc0b9002a0cdc1324051809e02e40008d8a809f02e400a8337005a006400082b91e3e00a40e0857500b1006605c8019009e042410b404f8af602e401680350499006605c802d003215b42bd8db5040a0c8a00cc0b9005a048410b832302de014200ac0190a4e362c01680151cae0064293804f097202e403285751ba62e2401481c080cb00b400a8e570032149c02784b90172386c5c4802900b337c40a88e06809f013c2b6857b1ba9013e70c85711ba1006600a8e57097202e401680010052019429383230242094c2b8857b02ee05046f5401580da02cc0278059003e00b406385ef059a0b145bc80150172149c2a780e6802b12ec25c80b9005a3b841a98fcd1d12005400c40e780ca057c08c40658a220d0c0b0806480db00d403680b90a4e0992036ca67029e031c00f80b9005a0d0c2fe8339001a002c299800301ce01b40278edf03d1039e05c8339001e12f400383de81b7051472b4035803e02e401a40d39cfa084a014c01f017200a205fc0d901a20f6404940998e7639ea030c33719360cec0f4815d0df5007e00f811f0172026403a80d101ba01847358f8102a502c609a829f028205a204cc0990162172c07a40b18132007c08f80b917fa037204cc01f023e02e4030409380da028a00fc0b9005a024c08f801f023e02e47c4802d012631146bd81ad1ac5024e78784bb0e6a12e433286951f423a2408380d901e60f64036818f05920b5412280d280cf155419181610ada36ec0d68c548013019c6d88dc300123152000c00101260ae41a9809302da0042000c0010795024e00085cb079605ac0568093171101860e68061022a086c6a840619af600246a9401f83c204540d88d60800314dc0738061003e00042e586fb054500966c38d7f022a3122000c537005a000400f80e7004a2e2406e401f8a6e00b400080b100c204dc2a7811f023601ac56480bf0132007a05fc0b10236018429b802d000204dc08f807d00f6153c03680bf0a622b3c2a480db16f104de03d801d026e400c03640618162018433c80e70b960992030c0b101ce01ec29b802d00023edc030806d037a052c1ef81e902f20fd4274805a82f307a464d80dc8297039c29b802d0002009420f8b890b7e016a073c537005a00042a780e705720d4c1a78e89004a01e40a940b1805a0ae40a58179016206ea0bcc04b1c9902c62a784e901620cec008409381be041c049416982d231d209ac1791bf50046008813482f30a7c0048c6882ef0b6c2ba85711bf905be10285751bdd059e51283bd10b9009606c80d10049058613d83230af615c46ff81ad18f104d66a88d61026a35b20afc1210af6380c70981411bd901461028050817732ec1028cb8803302ec00c406d80da006209dc13b0031013e0278018811b023400c415d855600620adc25b00310296052801882af065c00c414d832600620a3ce3d003105163fd8018827f075400c4139867a0062098ce23003104b63ca80188227076400c407380e60062085c10b0031043e1638018821b1ddc00c41058c660062081c2e7003103ee368801881f33ed400c40f59f8e0062079cff5003103be7f8801881d33f4c00c40e79fba0062071c6eb0031038679e801881bf3b7400c40db836e006206cc48d0031034623b8018818f123c00c40c58922006205cc3c70031) (ReplayFast.packedGroup 5 0xae000887300be20f2014c0010481005e2038016804b01d436f402381662e5a007c09b001d00760118b3c802f000467c804902ca08040b18add11f1000e06c80c502e6009400b801d0052015c001807b029100a606c8445089e144c1fd85c70065007600b802501b211142278bfd070a17241fd4017804a015c06c8029002e055400e802d02f50076014802501b201e4015401780ae111400b80a1034200bc00e817a805f00a401280d9005b3ba41c585c70155005e014802501b2005c015ce73098a093a014c02501b2031401480171da639cc73a83510a46173403d80028053009402b80d9005205ec7748f670716000a012c0010052036401d80250002002c1cc4025800200a406c803b00f60092014c0d9018a05ca00ec00101b203141204011803a0042009c29305fe2a945064009800200ec01782010092049c06a40038002015c01b800b0076000c12a85c1000a33ac2068d6c80070004005803700760e64105806f057500060048013006a000c000809f188215dc62440098052000c015809f001200040b5402b800200b403780408053000c0158039013e00a201cc001006f02ac07d85c104cd00d60048035000201fc05e802a806b01fc0158009005a0004095800302d602b44208e6f09de04fa014c02d000204ac055802901be1e2c13a4029800204e4055802d025204ac038807700064024014878a805700d4009802b0afa35f201ac03700ae00d40bf8013005615f46784035806a00ac009857d188d00de01a800100ae00b4095812900ee095c015857d002500ae0168001006a04ac0948d6d1882015c0bf818119d601dc6684013805a004c0048d40802700b469f80030002147c01a8129025630ec053884100ae00ac0c08013199500d604f8002806700cc1c580aa801f003c01f80a48067000c074402f805e010a015cce502fe34fa014c5c702ad00966c18d6b081633e2011c2cb004500262948008803f02a4422401585fe20e4524400b802a002c1de882f02ce0066076879a802b0ecc070805700160ef440e853f07da050c426400b82ce21b41d9829305ca005403a8057003225b417e8b9f0cd219ac7158e270dba073c01d80d9001602cc527813d1ffa0f642b789011491005643682e5052624a400c896d002a2e7c335861f032a04041cb80f080330ecc0a3816710da0b9414983b3149e0bfc5d886690cd6389c07086dd0c3e24a43c6856f0bc2121c01d810b14922b8c02b4015877a0a4c146892912da293c23a848b0fe2066c2b785e08023028406780e2801b00041e5400b81b2020a001c00300163ba4004800100d2000c0058ee91ac200240008d7b0332))) (q (q (ReplayFast.packedGroup 4 0x400c800b01de05140038efb03a600ac01d8057004610940104017802a004c00f8017126a051c059800715ae3bec0e98f511a9629fc2c6401f8032005400980570526007a011c0010166008c5a18c8c803f00040058033005a044c00f815908ea2a3c4fc402d805a0062019c0190016352c0598033020a035c30b8475102e27e2019c0f7003e0cac6a2402d820a035c136861702621a6c14a89a6802f0a4c00c4015803200cc00a8293002d005600c803301fe006417186010cd60bfc0c48669037e2a9430f805700320b8c5718a0d005a0052019c01912360bfc12f400b8002002a00bc0ff0031004e00c801700ae004c47e891b0616097a009c01915ba28944b6829303c6004a00bc01900ae005c5278add1269005e00080b3000e00ec0b98016805f01dc12b402b9b0601f46b6401f8006006404e82f7064e018c71940198002217402b8001003221cc000884d000221b43cd86e50c36007c0ef802b028a2082015c001025a21e200fc00110da1e6c07286e680330004436801915ca18b4373879a80330064000886d0f361b9c30482e5155e206200cc12d003e00044178001003221b200fc02f00020bfc1f0886d05ca1e6c3738609005601cc18a8289003d00be000886d0f361b9c304866110ad00b600080c3012219ac243810b0075) (ReplayFast.packedGroup 3 0x2e03c800b012a04bc02a400b800601e403a808b001a0e0c00980a3001600742e38ee3002a3b4c01480e2802b000c000818f00ea040c20a86870049004e02b80030032004c03a800b002a289429f801701ae1d4c08280af0306270a00bc01903d6270c039899505221a3c05b864b0dc5005603a801301de0064000800b01020b9414986010cd219bc713861d002e014c0648073015e030402e80150221005e00c800300020a4c17286010cd61b7417f800b03ee153c09d81f9038a0cac5248105088203ac0138087005d005601d80d70365004e00c807501de28d4527867301aa26bc03989c0800f004c00a8017146a)) (q (ReplayFast.packedGroup 2 0x2e3402381f701f900260008019007600241318c3319da33d4673803d010a0222007c0030002001c005807501461704182801a8017004c005800100d6003c03a8acf1cf60042005c0190002015c009800b0a9e07dc12b82351cf62c2407e400b801601d40098095000604bc05185cb0b82016c0b9810f046d) (ReplayFast.packedGroup 1 0x3800f0006000400c8057001601d4045800d071605ec1c183890026028c07785c70b820014004834d059e0f7402a854f0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22230 : (runProg 6 (evenMask 217) (s22230,get4 s22230 0) p22230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h84 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4736 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (R Z5631 u39 39) u90 90) u103 103),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R Z2186 u108 108),(R Z6636 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3325,Z7785,Z3325,Z3325⟩⟩,⟨⟨Z146,(R (R Z4910 u76 76) u96 96),Z146,Z146⟩,⟨Z1203,(R Z6002 u108 108),Z1203,Z1203⟩,⟨(R u45 Z2383 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3645⟩,⟨⟨Z357,(R Z5089 u90 90),Z357,Z357⟩,⟨(R u29 Z1564 29),Z6218,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z7322,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3992⟩,⟨⟨Z580,(R (R Z5423 u39 39) u103 103),Z580,Z580⟩,⟨Z1838,(R Z6424 u108 108),Z1838,Z1838⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z5708 u96 96) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2240 u108 108),Z6694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3403⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4958 u39 39) u76 76) u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1260 29),Z6052,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3758⟩,⟨⟨Z395,(R Z5147 u96 96),Z395,Z395⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6288,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7409 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z719 u80 80),(R Z5474 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u45 Z1879 45),Z6472,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2965 62),(R Z7547 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R (R (R Z4438 u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4815 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R Z5760 u102 102),Z1141,Z1141⟩,⟨(R u45 Z2305 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3498⟩,⟨⟨Z281,(R (R Z4985 u76 76) u90 90),Z281,Z281⟩,⟨(R u29 Z1477 29),Z6094,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),(R Z7153 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3808⟩,⟨⟨Z465,(R (R Z5214 u39 39) u103 103),Z465,Z465⟩,⟨Z1765,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7428 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,(R Z4142 u91 91)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5531 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,Z6554,Z2048,Z2048⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7659 u64 64),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4858 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R (R Z5827 u39 39) u103 103),Z1171,Z1171⟩,⟨(R u109 Z2328 109),Z6848,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3591⟩,⟨⟨(R Z323 u39 39),(R (R Z5023 u76 76) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1502 29),Z6146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),(R Z7291 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3876⟩,⟨⟨Z518,(R (R Z5259 u96 96) u102 102),Z518,Z518⟩,⟨Z1822,Z6362,Z1822,Z1822⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5587 u90 90) u91 91) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7748 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4740 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),(R (R Z5658 u91 91) u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2197,(R Z6644 u108 108),Z2197,Z2197⟩,⟨Z3339,(R Z7797 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z162 u20 20),(R Z4916 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u56 Z1210 56),Z6014,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 Z2395 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3672⟩,⟨⟨Z365,Z5110,Z365,Z365⟩,⟨(R u29 Z1568 29),Z6238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z7341,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4002 u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5435 u39 39) u90 90) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1850,Z6442,Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4382⟩⟩,⟨⟨⟨Z35,(R Z4773 u96 96),Z35,Z35⟩,⟨Z1107,(R (R Z5719 u96 96) u102 102),Z1107,Z1107⟩,⟨Z2251,Z6702,Z2251,Z2251⟩,Z3455⟩,⟨⟨(R u65 Z227 65),(R Z4965 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z6066,Z1317,Z1317⟩,⟨(R Z2482 u108 108),(R (R Z7074 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3763⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5157 u39 39) u102 102) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z724,(R (R Z5481 u39 39) u103 103),Z724,Z724⟩,⟨Z1937,Z6480,Z1937,Z1937⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7613 u108 108),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4466 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4826 u90 90) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,(R (R (R Z5789 u39 39) u102 102) u103 103),Z1145,Z1145⟩,⟨(R u109 Z2315 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨Z290,(R (R (R (R Z4994 u39 39) u76 76) u91 91) u103 103),Z290,Z290⟩,⟨(R u93 Z1487 93),Z6106,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3829⟩,⟨⟨Z476,(R (R Z5227 u39 39) u103 103),Z476,Z476⟩,⟨(R Z1791 u39 39),(R (R Z6330 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7432 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5543 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6562,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7671 u108 108),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6852,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3614⟩,⟨⟨Z334,(R (R (R Z5030 u39 39) u76 76) u103 103),Z334,Z334⟩,⟨(R u29 Z1506 29),Z6162,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩,⟨⟨Z531,(R Z5268 u102 102),Z531,Z531⟩,⟨Z1826,Z6378,Z1826,Z1826⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7459 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4250⟩,⟨⟨(R u84 Z972 84),(R (R (R (R Z5600 u39 39) u90 90) u96 96) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2152,Z6596,Z2152,Z2152⟩,⟨Z3255,Z7754,Z3255,Z3255⟩,(R (R Z4631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4750 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5675 u91 91) u102 102),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2211,Z6654,Z2211,Z2211⟩,⟨Z3359,(R Z7821 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4928 u76 76) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u56 Z1217 56),(R Z6026 u64 64),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2412 109),(R Z7009 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3716⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5119 u39 39) u90 90) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1595 93),Z6258,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),(R Z7376 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5449 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1857,Z6456,Z1857,Z1857⟩,⟨(R u113 Z2933 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4777,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1117,Z1117⟩,⟨Z2260,(R (R Z6749 u16 16) u80 80),Z2260,Z2260⟩,Z3462⟩,⟨⟨Z256,(R (R Z4970 u76 76) u102 102),Z256,Z256⟩,⟨Z1375,(R Z6076 u108 108),Z1375,Z1375⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7078 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3771⟩,⟨⟨(R u65 Z440 65),(R (R Z5166 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1735,(R (R Z6304 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2713 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4094 u76 76)⟩,⟨⟨Z768,Z5488,Z768,Z768⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨Z3018,Z7646,Z3018,Z3018⟩,(R Z4486 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4838 u91 91) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,(R Z5796 u102 102),Z1149,Z1149⟩,⟨(R u109 Z2319 109),Z6820,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3531⟩,⟨⟨(R Z297 u102 102),(R (R (R (R Z5004 u39 39) u76 76) u96 96) u103 103),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1492 93),Z6122,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3852⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5238 u90 90) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1813 u103 103),(R (R Z6340 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4186⟩,⟨⟨(R u84 Z922 84),(R Z5554 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6572,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7677 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R (R Z4590 u39 39) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4875 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5976,Z1193,Z1193⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6863 u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3618⟩,⟨⟨(R Z348 u103 103),(R Z5041 u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6182,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3885⟩,⟨⟨(R Z560 u76 76),(R Z5280 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1830,Z6392,Z1830,Z1830⟩,⟨(R u56 Z2844 56),(R (R Z7463 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4326 u96 96)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5608 u90 90) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2159,(R Z6604 u108 108),Z2159,Z2159⟩,⟨Z3263,(R Z7765 u64 64),Z3263,Z3263⟩,(R (R Z4648 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4756 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z5686 u39 39) u91 91) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z2236 u108 108),Z6676,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3385,(R Z7839 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z179 84),(R Z4952 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1233 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2435,Z7059,Z2435,Z2435⟩,Z3733⟩,⟨⟨Z383,(R (R Z5139 u96 96) u102 102),Z383,Z383⟩,⟨(R (R Z1630 u16 16) u64 64),Z6270,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4046⟩,⟨⟨(R Z694 u16 16),(R Z5464 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1866 u108 108),Z6464,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2946,(R (R Z7486 u16 16) u80 80),Z2946,Z2946⟩,(R (R Z4426 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,(R Z5733 u96 96),Z1135,Z1135⟩,⟨(R u45 Z2297 45),Z6774,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3491⟩,⟨⟨Z267,(R Z4978 u76 76),Z267,Z267⟩,⟨(R Z1383 u28 28),Z6086,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2506 113),Z7108,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3797⟩,⟨⟨(R u65 Z452 65),Z5182,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1760 u102 102),(R (R Z6316 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7424 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,Z4130⟩,⟨⟨Z776,(R Z5516 u90 90),Z776,Z776⟩,⟨(R u56 Z2044 56),(R Z6544 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3051 u91 91),(R Z7653 u108 108),(R Z3051 u91 91),(R Z3051 u91 91)⟩,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4849 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R Z5817 u39 39) u103 103),Z1160,Z1160⟩,⟨(R u109 Z2323 109),(R Z6841 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3572⟩,⟨⟨Z303,(R (R Z5011 u76 76) u96 96),Z303,Z303⟩,⟨(R u93 Z1498 93),Z6136,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5250 u39 39) u91 91) u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1818,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u56 Z2794 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R Z4206 u91 91)⟩,⟨⟨Z954,(R (R Z5561 u39 39) u103 103),Z954,Z954⟩,⟨(R u109 Z2110 109),Z6580,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7736,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4882 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,Z5992,Z1198,Z1198⟩,⟨(R u109 Z2359 109),Z6870,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩,⟨⟨(R Z352 u103 103),(R Z5061 u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1554 29),Z6196,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3978⟩,⟨⟨(R Z564 u91 91),(R (R Z5287 u39 39) u103 103),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1834,Z6410,Z1834,Z1834⟩,⟨(R u56 Z2852 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4336 u102 102)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5624 u90 90) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2182,Z6618,Z2182,Z2182⟩,⟨Z3318,(R Z7777 u108 108),Z3318,Z3318⟩,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4737 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5654 u91 91) u96 96) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2187,(R Z6638 u108 108),Z2187,Z2187⟩,⟨Z3328,(R Z7786 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z148,(R (R Z4912 u76 76) u102 102),Z148,Z148⟩,⟨Z1204,(R Z6004 u108 108),Z1204,Z1204⟩,⟨(R u45 Z2385 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3647⟩,⟨⟨Z359,(R Z5093 u102 102),Z359,Z359⟩,⟨(R u29 Z1565 29),Z6222,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z7334,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3994⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5426,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1845,Z6426,Z1845,Z1845⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4374 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1095,Z1095⟩,⟨Z2243,Z6696,Z2243,Z2243⟩,Z3434⟩,⟨⟨(R u1 Z195 1),(R Z4959 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z6054,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7070 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3759⟩,⟨⟨Z398,(R Z5148 u102 102),Z398,Z398⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6290 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2662 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4066 u76 76)⟩,⟨⟨(R Z720 u80 80),(R Z5475 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6474,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2970 u60 60),(R Z7550 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,(R (R Z5761 u39 39) u103 103),Z1142,Z1142⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3500⟩,⟨⟨Z284,(R (R Z4986 u76 76) u90 90),Z284,Z284⟩,⟨(R (R u29 Z1483 29) u61 61),Z6096,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2511 113),(R Z7156 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3823⟩,⟨⟨Z471,Z5216,Z471,Z471⟩,⟨(R Z1786 u39 39),(R (R Z6326 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u56 Z2750 56),(R (R Z7429 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2049 56),Z6556,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7667 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4859 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z5831 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2329,(R Z6849 u108 108),Z2329,Z2329⟩,Z3594⟩,⟨⟨Z328,(R (R Z5024 u76 76) u102 102),Z328,Z328⟩,⟨(R u29 Z1503 29),Z6150,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3877⟩,⟨⟨Z519,(R (R (R Z5260 u39 39) u96 96) u103 103),Z519,Z519⟩,⟨Z1823,Z6366,Z1823,Z1823⟩,⟨(R Z2835 u120 120),(R (R Z7455 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5589 u90 90) u91 91) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2146,Z6590,Z2146,Z2146⟩,⟨Z3242,(R Z7749 u108 108),Z3242,Z3242⟩,(R (R Z4623 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4741 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2198,(R Z6648 u108 108),Z2198,Z2198⟩,⟨Z3351,(R (R Z7802 u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z163,(R Z4920 u76 76),Z163,Z163⟩,⟨(R u56 Z1211 56),Z6016,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z2398 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3675⟩,⟨⟨Z366,Z5114,Z366,Z366⟩,⟨(R u29 Z1569 29),Z6242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),(R Z7355 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5436 u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1851,Z6444,Z1851,Z1851⟩,⟨(R u49 Z2902 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5720 u96 96) u102 102),Z1108,Z1108⟩,⟨Z2253,(R Z6706 u64 64),Z2253,Z2253⟩,Z3456⟩,⟨⟨(R u65 Z233 65),(R (R Z4966 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,Z6068,Z1325,Z1325⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3764⟩,⟨⟨(R Z405 u80 80),(R Z5159 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6300 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R Z745 u16 16),(R (R Z5482 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1940,Z6484,Z1940,Z1940⟩,⟨Z2999,Z7619,Z2999,Z2999⟩,(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4827 u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R (R (R Z5790 u39 39) u102 102) u103 103),Z1146,Z1146⟩,⟨(R u109 Z2316 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩,⟨⟨Z294,(R (R Z4997 u76 76) u91 91),Z294,Z294⟩,⟨(R u93 Z1488 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩,⟨⟨Z478,Z5229,Z478,Z478⟩,⟨Z1799,(R (R Z6332 u16 16) u80 80),Z1799,Z1799⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5551 u39 39) u102 102) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6564,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R Z7672 u64 64) u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4867,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,(R (R Z5970 u16 16) u80 80),Z1183,Z1183⟩,⟨(R u45 Z2333 45),(R Z6856 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3615⟩,⟨⟨Z340,(R (R (R Z5031 u39 39) u76 76) u103 103),Z340,Z340⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6164,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2551 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩,⟨⟨Z551,(R (R Z5269 u39 39) u103 103),Z551,Z551⟩,⟨Z1827,Z6382,Z1827,Z1827⟩,⟨(R Z2839 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4314⟩,⟨⟨(R Z988 u91 91),(R (R Z5601 u90 90) u96 96),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2153,(R Z6598 u64 64),Z2153,Z2153⟩,⟨Z3258,Z7755,Z3258,Z3258⟩,(R (R Z4632 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4751,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1038 84),(R (R Z5679 u91 91) u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2229,Z6658,Z2229,Z2229⟩,⟨Z3372,(R (R Z7822 u64 64) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z167 u20 20),(R (R (R Z4929 u39 39) u76 76) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u56 Z1221 56),Z6030,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2420 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3725⟩,⟨⟨(R Z379 u16 16),(R Z5122 u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6262,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2612 113),(R Z7377 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4022⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5455 u96 96) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1860,Z6458,Z1860,Z1860⟩,⟨(R u113 Z2934 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1119,Z1119⟩,⟨(R Z2263 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3465⟩,⟨⟨Z261,(R (R (R Z4971 u39 39) u76 76) u103 103),Z261,Z261⟩,⟨Z1378,Z6078,Z1378,Z1378⟩,⟨(R u49 Z2490 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3773⟩,⟨⟨(R u65 Z441 65),(R (R Z5167 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1736,(R (R Z6310 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2719 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R Z772 u80 80),(R (R Z5509 u90 90) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2030,Z6536,Z2030,Z2030⟩,⟨(R Z3020 u60 60),Z7647,(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4490 u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z4840 u91 91) u102 102),Z87,Z87⟩,⟨Z1154,(R Z5797 u102 102),Z1154,Z1154⟩,⟨(R u109 Z2320 109),(R Z6822 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3536⟩,⟨⟨(R Z298 u102 102),(R (R Z5005 u76 76) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1494 93),Z6130,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5239 u39 39) u90 90) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1814 u103 103),(R (R Z6341 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7447 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,Z4188⟩,⟨⟨(R Z934 u90 90),(R Z5558 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2083,(R Z6574 u108 108),Z2083,Z2083⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7681 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R (R Z4591 u39 39) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4876 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,Z5978,Z1195,Z1195⟩,⟨(R u45 Z2338 45),(R Z6864 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3619⟩,⟨⟨(R Z349 u103 103),(R Z5046 u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1534 93),Z6186,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3886⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z5284 u102 102),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1831,Z6396,Z1831,Z1831⟩,⟨(R u56 Z2846 56),(R (R Z7464 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4330⟩,⟨⟨(R u84 Z1019 84),(R (R (R (R Z5617 u39 39) u90 90) u102 102) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2170,Z6606,Z2170,Z2170⟩,⟨(R u124 Z3296 124),(R Z7769 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R Z5688 u91 91),Z1065,Z1065⟩,⟨(R Z2237 u108 108),Z6680,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3393,(R Z7845 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z180,(R (R Z4954 u76 76) u91 91),Z180,Z180⟩,⟨(R u84 Z1239 84),(R (R Z6044 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2456 u64 64),(R Z7061 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3739⟩,⟨⟨Z386,(R (R (R Z5140 u39 39) u96 96) u103 103),Z386,Z386⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6272,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4048⟩,⟨⟨(R Z695 u16 16),(R (R Z5465 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1868 u108 108),(R Z6466 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2952 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩,(R (R Z4428 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4804 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,(R Z5738 u96 96),Z1136,Z1136⟩,⟨(R u45 Z2299 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩,⟨⟨Z270,(R (R (R Z4980 u76 76) u90 90) u96 96),Z270,Z270⟩,⟨(R u29 Z1468 29),Z6088,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z7112,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3799⟩,⟨⟨Z459,(R Z5209 u90 90),Z459,Z459⟩,⟨(R Z1761 u102 102),(R (R Z6318 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2742 62),(R (R Z7425 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4132⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5523 u91 91) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2045,Z6546,Z2045,Z2045⟩,⟨(R u124 Z3079 124),Z7654,(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4850 u96 96) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z5818 u39 39) u103 103),Z1165,Z1165⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3574⟩,⟨⟨Z308,(R Z5014 u76 76),Z308,Z308⟩,⟨(R u93 Z1499 93),Z6138,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5252 u91 91),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1819,Z6350,Z1819,Z1819⟩,⟨(R u56 Z2796 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4210 u96 96)⟩,⟨⟨Z955,(R (R Z5565 u39 39) u103 103),Z955,Z955⟩,⟨(R u109 Z2116 109),Z6582,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,Z7737,Z3211,Z3211⟩,(R Z4597 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4907 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z5994,Z1199,Z1199⟩,⟨(R u109 Z2362 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3641⟩,⟨⟨Z353,(R Z5064 u102 102),Z353,Z353⟩,⟨(R u29 Z1555 29),Z6198,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z7311,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3980⟩,⟨⟨Z567,(R (R Z5291 u39 39) u103 103),Z567,Z567⟩,⟨Z1835,Z6414,Z1835,Z1835⟩,⟨(R u56 Z2853 56),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (R Z5625 u39 39) u90 90) u103 103),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R Z2183 u108 108),Z6620,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R Z7778 u108 108),Z3319,Z3319⟩,Z4690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4738 u76 76) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R (R Z5655 u39 39) u91 91) u96 96) u103 103),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R Z2188 u108 108),(R Z6640 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3335,Z7787,Z3335,Z3335⟩⟩,⟨⟨Z152,(R (R (R Z4913 u39 39) u76 76) u103 103),Z152,Z152⟩,⟨(R u56 Z1205 56),Z6010,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z2386 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3649⟩,⟨⟨Z360,(R (R Z5094 u39 39) u103 103),Z360,Z360⟩,⟨(R u29 Z1566 29),(R Z6232 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R Z7336 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3996⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5432 u90 90) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R (R (R Z5717 u39 39) u96 96) u102 102) u103 103),Z1101,Z1101⟩,⟨Z2246,(R Z6698 u64 64),Z2246,Z2246⟩,Z3451⟩,⟨⟨(R u1 Z200 1),(R Z4960 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6062,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2469,(R (R Z7072 u16 16) u80 80),Z2469,Z2469⟩,Z3760⟩,⟨⟨(R Z400 u80 80),(R (R Z5149 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2668 124),(R (R Z7411 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R Z721 u80 80),(R Z5476 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1934,Z6476,Z1934,Z1934⟩,⟨(R u124 Z2975 124),Z7572,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4446 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4818 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1143,(R (R Z5763 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u109 Z2313 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3501⟩,⟨⟨Z285,(R (R (R Z4991 u76 76) u91 91) u96 96),Z285,Z285⟩,⟨(R u93 Z1484 93),(R Z6098 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z7159,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3826⟩,⟨⟨Z472,Z5217,Z472,Z472⟩,⟨(R Z1788 u39 39),(R (R Z6328 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2752 62),(R (R Z7430 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4152⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2050 56),Z6558,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3089 124),(R Z7668 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4860 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,Z5954,Z1173,Z1173⟩,⟨(R u45 Z2330 45),Z6850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩,⟨⟨Z331,(R (R Z5028 u76 76) u102 102),Z331,Z331⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6154,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2531 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3878⟩,⟨⟨Z522,(R Z5262 u96 96),Z522,Z522⟩,⟨Z1824,Z6368,Z1824,Z1824⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7456 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4226⟩,⟨⟨(R u84 Z968 84),(R (R (R (R Z5590 u39 39) u90 90) u91 91) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2150,Z6592,Z2150,Z2150⟩,⟨Z3244,(R Z7750 u108 108),Z3244,Z3244⟩,(R (R Z4628 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4743 u39 39) u76 76) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R (R (R Z5672 u39 39) u91 91) u102 102) u103 103),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2199,(R (R Z6650 u64 64) u108 108),Z2199,Z2199⟩,⟨Z3352,(R Z7818 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z164 u20 20),(R Z4923 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1215,Z6022,Z1215,Z1215⟩,⟨(R u109 Z2409 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3677⟩,⟨⟨Z369,(R (R Z5116 u90 90) u96 96),Z369,Z369⟩,⟨(R u93 Z1593 93),Z6246,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z7357,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4016 u102 102)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5438 u90 90),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1854,(R Z6446 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2921 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4775 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,(R (R Z5724 u96 96) u102 102),Z1111,Z1111⟩,⟨Z2255,(R (R Z6716 u16 16) u80 80),Z2255,Z2255⟩,Z3458⟩,⟨⟨Z244,(R (R Z4967 u76 76) u91 91),Z244,Z244⟩,⟨Z1327,Z6070,Z1327,Z1327⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7076 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3765⟩,⟨⟨Z429,(R Z5160 u102 102),Z429,Z429⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6301 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2705 u61 61),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z2705 u61 61),(R Z2705 u61 61)⟩,(R (R (R Z4090 u39 39) u76 76) u103 103)⟩,⟨⟨(R Z747 u16 16),(R (R Z5483 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1943,Z6486,Z1943,Z1943⟩,⟨Z3015,Z7643,Z3015,Z3015⟩,(R (R Z4478 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4830 u39 39) u90 90) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,(R (R (R Z5791 u39 39) u102 102) u103 103),Z1147,Z1147⟩,⟨(R u109 Z2317 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3527⟩,⟨⟨(R Z295 u102 102),(R (R Z5001 u76 76) u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1490 93),Z6114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3847⟩,⟨⟨Z492,Z5230,Z492,Z492⟩,⟨Z1800,(R (R Z6334 u16 16) u80 80),Z1800,Z1800⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7444 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R Z907 u20 20),(R Z5552 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6568 u64 64),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7673,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4868 u39 39) u102 102) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,(R (R Z5972 u16 16) u80 80),Z1184,Z1184⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6857,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3616⟩,⟨⟨Z343,(R (R (R Z5035 u39 39) u76 76) u103 103),Z343,Z343⟩,⟨(R u29 Z1508 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3882⟩,⟨⟨Z556,(R (R (R Z5277 u39 39) u102 102) u103 103),Z556,Z556⟩,⟨Z1828,Z6386,Z1828,Z1828⟩,⟨(R u56 Z2841 56),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4318 u90 90)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5603 u90 90) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2156,(R Z6600 u64 64),Z2156,Z2156⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩,(R (R Z4646 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R (R Z5681 u39 39) u91 91) u103 103),Z1042,Z1042⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨Z3375,(R Z7823 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z173 84),(R Z4932 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1228 84),Z6034,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2421 109),Z7023,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3729⟩,⟨⟨Z380,(R (R Z5129 u91 91) u102 102),Z380,Z380⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6266 u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2613 113),Z7386,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4024⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1863,Z6460,Z1863,Z1863⟩,⟨(R u113 Z2939 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1124,Z1124⟩,⟨(R Z2266 u60 60),Z6767,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3488⟩,⟨⟨Z262,(R Z4972 u76 76),Z262,Z262⟩,⟨Z1380,Z6082,Z1380,Z1380⟩,⟨(R u49 Z2497 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3793⟩,⟨⟨(R u65 Z446 65),(R (R Z5171 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1753,(R (R Z6312 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2720 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z773 u80 80),(R (R Z5512 u90 90) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2041,Z6538,Z2041,Z2041⟩,⟨(R u124 Z3026 124),Z7648,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4512 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4841 u39 39) u91 91) u103 103),Z88,Z88⟩,⟨Z1155,(R Z5806 u102 102),Z1155,Z1155⟩,⟨(R u109 Z2321 109),Z6823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3540⟩,⟨⟨(R Z299 u102 102),(R (R Z5006 u76 76) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1496 93),Z6132,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5247 u91 91) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1815,(R (R Z6344 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2787,(R (R Z7448 u16 16) u80 80),Z2787,Z2787⟩,Z4198⟩,⟨⟨Z936,(R (R Z5559 u39 39) u103 103),Z936,Z936⟩,⟨(R u45 Z2084 45),(R Z6576 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7684 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R (R (R Z4592 u39 39) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4877 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1196,Z5982,Z1196,Z1196⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6865 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3620⟩,⟨⟨(R Z350 u103 103),(R Z5050 u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6188,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2557 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5285 u39 39) u103 103),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1832,(R Z6398 u64 64),Z1832,Z1832⟩,⟨(R u56 Z2847 56),(R (R Z7465 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4332⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R (R Z5619 u90 90) u102 102),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2171,Z6614,Z2171,Z2171⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z7770,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4760 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z5693 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2238 u108 108),Z6690,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3395⟩,⟨⟨(R u84 Z183 84),(R (R Z4955 u76 76) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1251 u96 96) u120 120),Z6046,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7066,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3741⟩,⟨⟨Z389,(R Z5141 u96 96),Z389,Z389⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6278,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2626,(R (R Z7403 u16 16) u80 80),Z2626,Z2626⟩,(R Z4050 u76 76)⟩,⟨⟨Z714,Z5472,Z714,Z714⟩,⟨(R Z1869 u108 108),(R Z6468 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2953 62),(R Z7532 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R Z4432 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4805 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R Z5746 u96 96),Z1137,Z1137⟩,⟨(R u45 Z2301 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495⟩,⟨⟨Z275,(R (R (R Z4982 u76 76) u90 90) u102 102),Z275,Z275⟩,⟨(R u29 Z1470 29),Z6090,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),(R Z7138 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨Z460,Z5212,Z460,Z460⟩,⟨Z1762,(R (R Z6320 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u62 Z2743 62),(R (R Z7426 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4134⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5524 u39 39) u91 91) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 Z2046 56),Z6550,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7655,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R (R (R Z4524 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4851 u39 39) u96 96) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5822 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3575⟩,⟨⟨Z317,(R (R (R (R Z5021 u39 39) u76 76) u102 102) u103 103),Z317,Z317⟩,⟨Z1500,(R Z6142 u108 108),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3874⟩,⟨⟨Z512,(R Z5253 u91 91),Z512,Z512⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,⟨Z2828,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2828,Z2828⟩,(R Z4218 u102 102)⟩,⟨⟨(R Z957 u20 20),Z5571,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2122 109),Z6584,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7741 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4600 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z4908 u76 76) u90 90),Z139,Z139⟩,⟨Z1200,Z5996,Z1200,Z1200⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3642⟩,⟨⟨Z354,(R (R Z5065 u39 39) u103 103),Z354,Z354⟩,⟨(R u29 Z1556 29),Z6202,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z7313 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3990⟩,⟨⟨Z569,Z5298,Z569,Z569⟩,⟨Z1836,Z6416,Z1836,Z1836⟩,⟨(R u56 Z2856 56),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R (R Z5626 u39 39) u90 90) u103 103),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R Z2184 u108 108),(R Z6630 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3320,Z7782,Z3320,Z3320⟩,(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4739 u76 76) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z5657 u91 91) u96 96),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2189,(R Z6642 u108 108),Z2189,Z2189⟩,⟨Z3337,(R Z7793 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z159,(R Z4915 u76 76),Z159,Z159⟩,⟨Z1209,Z6012,Z1209,Z1209⟩,⟨(R u45 Z2394 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3651⟩,⟨⟨Z363,(R (R Z5107 u39 39) u103 103),Z363,Z363⟩,⟨(R u29 Z1567 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z7338,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3998 u90 90)⟩,⟨⟨Z618,(R (R Z5434 u90 90) u102 102),Z618,Z618⟩,⟨Z1848,Z6434,Z1848,Z1848⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4381⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4772 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R (R Z5718 u96 96) u102 102),Z1102,Z1102⟩,⟨Z2249,(R Z6700 u64 64),Z2249,Z2249⟩,Z3452⟩,⟨⟨(R u65 Z221 65),(R Z4961 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z6064,Z1316,Z1316⟩,⟨Z2475,(R (R Z7073 u16 16) u80 80),Z2475,Z2475⟩,Z3762⟩,⟨⟨Z402,Z5156,Z402,Z402⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6296 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7413 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,(R Z4084 u76 76)⟩,⟨⟨Z722,(R Z5480 u102 102),Z722,Z722⟩,⟨Z1936,Z6478,Z1936,Z1936⟩,⟨(R u124 Z2986 124),Z7595,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1144,(R (R Z5767 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u109 Z2314 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3505⟩,⟨⟨Z287,(R (R (R Z4993 u76 76) u91 91) u102 102),Z287,Z287⟩,⟨(R u93 Z1486 93),Z6102,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3827⟩,⟨⟨Z475,Z5221,Z475,Z475⟩,⟨Z1789,(R (R Z6329 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u62 Z2754 62),(R (R Z7431 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4156 u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2074,Z6560,Z2074,Z2074⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7669 u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,Z5958,Z1180,Z1180⟩,⟨(R u45 Z2331 45),Z6851,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨Z332,(R (R (R Z5029 u39 39) u76 76) u103 103),Z332,Z332⟩,⟨(R u29 Z1505 29),Z6156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3879⟩,⟨⟨Z524,(R Z5263 u96 96),Z524,Z524⟩,⟨Z1825,(R Z6374 u108 108),Z1825,Z1825⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7457 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4230⟩,⟨⟨(R u84 Z969 84),(R (R (R Z5599 u90 90) u96 96) u102 102),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2151,Z6594,Z2151,Z2151⟩,⟨Z3246,(R Z7752 u108 108),Z3246,Z3246⟩,(R (R Z4630 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4744 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),(R (R Z5674 u91 91) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2209,(R (R Z6652 u64 64) u108 108),Z2209,Z2209⟩,⟨Z3357,(R Z7819 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4925 u76 76) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1216 56),Z6024,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2411 109),Z6976,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3710⟩,⟨⟨Z372,(R (R Z5118 u90 90) u102 102),Z372,Z372⟩,⟨(R u93 Z1594 93),Z6256,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),Z7364,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5445 u91 91) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1856,Z6454,Z1856,Z1856⟩,⟨(R u113 Z2927 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4776 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1114,Z1114⟩,⟨Z2257,(R (R Z6733 u16 16) u80 80),Z2257,Z2257⟩,Z3460⟩,⟨⟨Z247,(R (R Z4968 u76 76) u96 96),Z247,Z247⟩,⟨(R Z1330 u28 28),(R Z6074 u108 108),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7077 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3767⟩,⟨⟨(R u65 Z434 65),(R Z5164 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,(R (R Z6302 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R (R Z4091 u39 39) u76 76) u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z5487 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1945,(R Z6490 u64 64),Z1945,Z1945⟩,⟨Z3017,(R Z7645 u108 108),Z3017,Z3017⟩,(R (R (R Z4482 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4831 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R (R Z5795 u39 39) u102 102) u103 103),Z1148,Z1148⟩,⟨(R u109 Z2318 109),Z6819,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3528⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1491 93),Z6118,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3850⟩,⟨⟨Z503,(R (R Z5236 u90 90) u96 96),Z503,Z503⟩,⟨(R Z1812 u103 103),(R (R Z6336 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7445 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,Z4162⟩,⟨⟨(R u84 Z921 84),(R Z5553 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6570,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7674,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4869 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,Z5974,Z1190,Z1190⟩,⟨(R u45 Z2336 45),(R Z6862 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩,⟨⟨Z347,(R Z5037 u76 76),Z347,Z347⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6178,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2554 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3883⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5279 u102 102),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1829,Z6390,Z1829,Z1829⟩,⟨(R u56 Z2843 56),(R (R Z7462 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R Z5607 u90 90) u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2157,(R Z6602 u108 108),Z2157,Z2157⟩,⟨Z3261,Z7759,Z3261,Z3261⟩,(R (R Z4647 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4755 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5682 u39 39) u91 91) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2235,Z6666,Z2235,Z2235⟩,⟨Z3382,Z7833,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z177 84),(R Z4936 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1230,Z6038,Z1230,Z1230⟩,⟨(R u109 Z2424 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3730⟩,⟨⟨Z382,(R Z5133 u91 91),Z382,Z382⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6268 u108 108),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4026⟩,⟨⟨Z671,(R Z5459 u96 96),Z671,Z671⟩,⟨(R Z1865 u108 108),Z6462,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2942,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2942,Z2942⟩,(R (R Z4422 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4802 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z5732 u96 96),Z1134,Z1134⟩,⟨(R Z2267 u60 60),Z6773,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3489⟩,⟨⟨Z263,(R Z4973 u76 76),Z263,Z263⟩,⟨(R Z1381 u28 28),Z6084,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2505 49),Z7082,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩,⟨⟨(R u65 Z447 65),Z5172,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1759 u102 102),(R (R Z6314 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z4122⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5513 u39 39) u90 90) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u56 Z2042 56),(R Z6542 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3031 124),(R Z7651 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R (R Z4520 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4848 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R Z5810 u102 102),Z1158,Z1158⟩,⟨(R u109 Z2322 109),Z6840,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨Z300,(R (R Z5007 u76 76) u96 96),Z300,Z300⟩,⟨(R u93 Z1497 93),Z6134,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5249 u91 91) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1817 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2791 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(R Z4202 u90 90)⟩,⟨⟨Z953,(R (R Z5560 u39 39) u103 103),Z953,Z953⟩,⟨(R u45 Z2096 45),Z6578,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7734 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4594 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4878 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,Z5990,Z1197,Z1197⟩,⟨(R u109 Z2356 109),Z6869,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩,⟨⟨(R Z351 u103 103),Z5058,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1553,Z6194,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R (R Z5286 u39 39) u103 103),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1833,Z6402,Z1833,Z1833⟩,⟨(R u56 Z2850 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4334 u102 102)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5620 u90 90) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2179,Z6616,Z2179,Z2179⟩,⟨Z3317,(R Z7776 u108 108),Z3317,Z3317⟩,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R Z5701 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2239 u108 108),Z6692,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3397⟩,⟨⟨(R u84 Z186 84),(R (R Z4957 u76 76) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1255 29),Z6050,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3756⟩,⟨⟨Z392,(R Z5143 u96 96),Z392,Z392⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R Z7406 u16 16) u80 80),Z2628,Z2628⟩,(R Z4054 u76 76)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5473 u39 39) u102 102) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1870 u108 108),Z6470,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2964 62),Z7537,(R u62 Z2964 62),(R u62 Z2964 62)⟩,(R (R Z4434 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4814 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R (R (R Z5753 u39 39) u102 102) u103 103),Z1140,Z1140⟩,⟨(R u45 Z2303 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3496⟩,⟨⟨Z276,(R (R (R (R Z4983 u39 39) u76 76) u90 90) u103 103),Z276,Z276⟩,⟨(R u29 Z1474 29),Z6092,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2509 113),Z7143,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3806⟩,⟨⟨Z462,(R Z5213 u102 102),Z462,Z462⟩,⟨(R Z1763 u102 102),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,(R Z4138 u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5527 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u56 Z2047 56),Z6552,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3083 124),Z7658,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4852 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R (R Z5823 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u109 Z2326 109),Z6844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩,⟨⟨Z321,(R (R Z5022 u76 76) u102 102),Z321,Z321⟩,⟨(R u29 Z1501 29),(R Z6144 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩,⟨⟨Z516,(R Z5257 u91 91),Z516,Z516⟩,⟨Z1821,Z6354,Z1821,Z1821⟩,⟨Z2831,(R (R Z7453 u16 16) u80 80),Z2831,Z2831⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R Z958 u20 20),Z5576,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2133,Z6586,Z2133,Z2133⟩,⟨(R (R Z3234 u61 61) u64 64),Z7742,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4601 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4909 u76 76) u91 91),Z141,Z141⟩,⟨Z1201,Z5998,Z1201,Z1201⟩,⟨Z2382,(R (R Z6932 u16 16) u80 80),Z2382,Z2382⟩,Z3644⟩,⟨⟨Z356,Z5068,Z356,Z356⟩,⟨(R u29 Z1557 29),(R Z6206 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z7318,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3991⟩,⟨⟨Z574,Z5302,Z574,Z574⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R u56 Z2859 56),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4342⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z5627 u39 39) u90 90) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2185 u108 108),(R Z6632 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3324,Z7783,Z3324,Z3324⟩,(R Z4734 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22230 ok22230)
