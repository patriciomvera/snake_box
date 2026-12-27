import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114603713) (lf 7674593210272011567118) (lf 57349)) (node (lf 88253503491431971867082756) (lf 116559172272212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 7084369466302363254814) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 1130511268139532302) (lf 15101305041) (lf 15101305041))) (node (node (lf 40134925950981) (lf 3375405) (lf 8707800032884510294036) (lf 40134925950981)) (node (lf 97318390292621) (lf 819734302253563920) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 1144024264971190312) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 783705509597364358) (lf 3228003) (lf 8781532974780047196196) (lf 783705509597364358)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1008905279020580916) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 1130537662861443182) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044239291965446) (lf 11677491246) (lf 1108019660563857524) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120885321) (lf 1144030862041284692) (lf 8120885321) (lf 8120885321)) (node (lf 69827109511223) (lf 9003074032256896827400) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1204359) (lf 3326211) (lf 8560172033800502018062) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 117657408552976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575601) (lf 7896161313535881281566) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 1044920335634071572) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3309881) (lf 6789149499130388987926) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 9371864802941729341456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 1144037459110920232) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 138005085290612) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697059465) (lf 3211631) (lf 936845490657034278) (lf 114908697059465)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 954863184614424630) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 8559928836122088685576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237141) (lf 14362001475) (lf 8781713129760258621496) (lf 1237141)) (node (lf 499739) (lf 917582) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 1130481580922486792) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 792724803277864972) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 8707538824106122330132) (lf 9463472261)) (node (lf 57728185999399) (lf 711647914015047696) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 810742494416699432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 7231952421693516349462) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 9372080975723843518480) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 8264961095818015064110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712109) (lf 1130517868833275972) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1543675923) (lf 3277175) (lf 8560226090190170095654) (lf 1543675923)) (node (lf 31339772698647) (lf 116560312827956) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 954868681635692608) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 89620801503262) (lf 9076870055333542608976) (lf 1302559)) (node (lf 2056371) (lf 15033368672) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130517864806744072) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 9076734909961325903884) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 882802293920530452) (lf 2617368583)) (node (lf 11745452171) (lf 774698308798349328) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964839556) (lf 100060793061416) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449944167) (lf 1130538757407031332) (lf 7449944167) (lf 7449944167))) (node (node (lf 25839664226315) (lf 3211609) (lf 882802294994272292) (lf 25839664226315)) (node (lf 97318524526737) (lf 139648580960286) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 9298122879135705120814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130538760359821392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925139) (lf 3441023) (lf 936856486444400708) (lf 12147925139)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 9298113888429124780108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 8560117987306438590472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843345) (lf 864786796906020910) (lf 1843345) (lf 1843345)) (node (lf 16980091061) (lf 86868935114782) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 138000521592844) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 7674521152677973508110) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548869) (lf 139654889996480) (lf 9076545759876487626766) (lf 548869)) (node (lf 99517413499013) (lf 138549404860528) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 819742001653530654) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 1062934733740933134) (lf 876645) (lf 876645))) (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 9003056024455457079316) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 9297978747454954586128) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028745) (lf 1135019264605519912) (lf 7047028745) (lf 7047028745)) (node (lf 57731139051561) (lf 138001058758712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187857) (lf 3178857) (lf 8707800041680603316260) (lf 1187857)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 9298167918430513791028) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 6124949611188743929864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 12214362166) (lf 8781532985775163473976) (lf 10671546503)) (node (lf 11511056563710617616424) (lf 139651399532616) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8120967241) (lf 1144037459111116896) (lf 8120967241) (lf 8120967241)) (node (lf 113039213253971786519593046) (lf 9076437672385918910476) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 729663413244969092) (lf 3514795) (lf 9002947934765865107470) (lf 729663413244969092)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581245) (lf 9371900839435329765406) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 1130534358286712852) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3506491) (lf 8707610882799672016918) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1134986279256702992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656552321162) (lf 138546787581992) (lf 128656552321162) (lf 128656552321162)) (node (lf 15638233288) (lf 1130511270958104632) (lf 15638233288) (lf 15638233288))) (node (node (lf 9731940489) (lf 3408241) (lf 1107982276497424422) (lf 9731940489)) (node (lf 101716973625493) (lf 116559910174766) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912656949392) (lf 9371954895824997842998) (lf 114912656949392) (lf 114912656949392)) (node (lf 1657386792662171728) (lf 7231799291609604079624) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1515671) (lf 917539) (lf 8707800059272789360708) (lf 1515671)) (node (lf 94905178124558540946620442) (lf 117661971955796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 828759097855115276) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 57727112224777) (lf 810727101253877776) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 864786790262095912) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 138000521789476) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3391821) (lf 8781532967083465801750) (lf 95117487743109)) (node (lf 131403519221903) (lf 98966650126366) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 900815591039369262) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1130533261996294212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3449251) (lf 9076734924254977064998) (lf 12013707411)) (node (lf 65424633159703) (lf 12080578612) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818709) (lf 105561170247744) (lf 5704818709) (lf 5704818709)) (node (lf 68727329415253) (lf 8707610875103090622472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551816850382935736334) (lf 98966985670696) (lf 9076861061328427384936) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 16912449648) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1130533257969762312) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 9076861010750892507148) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 1098975076034707476) (lf 11208302727)) (node (lf 1417261) (lf 783705508053106704) (lf 1417261) (lf 1417261)) (node (lf 15503908999) (lf 100063074762792) (lf 15503908999) (lf 15503908999)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 3359067) (lf 1071953479344177188) (lf 25840603750411)) (node (lf 97318457409680) (lf 12214255656) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898083468) (lf 1135002771931463726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 1130534363923857512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295408773) (lf 10939924496) (lf 1062963873080770640) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 12885540928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054807) (lf 1144026463994773580) (lf 6376054807) (lf 6376054807)) (node (lf 134705544077493) (lf 8560172030501967134728) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 98966986162228) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 774706002561171486) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 936833944040112140) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544902529118) (lf 9076473702282449567758) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1044931880103510030) (lf 155659)) (node (lf 1026919682631049378) (lf 95667175669776) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 900806792127774750) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 738675560972320788) (lf 876647) (lf 876647))) (node (node (lf 9731907719) (lf 3522863) (lf 6125057705276382412822) (lf 9731907719)) (node (lf 103915728511117) (lf 9371810759746200797200) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 139646433083432) (lf 15638077641) (lf 15638077641)) (node (lf 66527500509225) (lf 138002669371472) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361882121) (lf 3309929) (lf 8707908128071660404772) (lf 44531361882121)) (node (lf 64325255864341) (lf 117659287601196) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 864791192066850870) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017663206) (lf 8559919828922833928200) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14429642887) (lf 13691543628) (lf 8707800052675719594040) (lf 14429642887)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248956256328) (lf 137997836312584) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204310421687) (lf 8559955859918876213260) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 9076842997451894620174) (lf 2483101701)) (node (lf 1035927981531652258) (lf 6420178585559972954128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581233) (lf 1008893186003435550) (lf 1581233) (lf 1581233)) (node (lf 1089999768121016482) (lf 96767426347030) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 828759098526203926) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9298113855443775946768) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 7895990184446622285868) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940557) (lf 3359091) (lf 8707691956389057855526) (lf 14026940557)) (node (lf 134702322458773) (lf 11677925422) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 792723703497785352) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416360585) (lf 983107) (lf 9003056050843736145988) (lf 12416360585)) (node (lf 1548443) (lf 138552693194836) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130494775062216712) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 1071953477733564428) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 9076536755975767752724) (lf 13221666949)) (node (lf 10920940896786378424328) (lf 79170072018960) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125908377247941) (lf 95665565057064) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 936838892849070116) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 3359055) (lf 792724804888477732) (lf 774698310208405636)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 954858784151945262) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 1044949473161969744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 3391869) (lf 9076861025044543668262) (lf 14161436819)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 1144024264971518024) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 936845488643768328) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 7516520483) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 139654889193596) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130537656016338952) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 792714907807285262) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1171591) (lf 3162407) (lf 8707691946493453205524) (lf 1171591)) (node (lf 33538124849165) (lf 7084360451406527102992) (lf 33538124849165) (lf 33538124849165)) (node (lf 126458200129670) (lf 954868679756480552) (lf 126458200129670) (lf 126458200129670)) (node (lf 1908967) (lf 1130517866820010022) (lf 1908967) (lf 1908967))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 7674674287159932289060) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 639016) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 7527136372163099492404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135037413527748780) (lf 1071986464089030764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 918823943845543952) (lf 1062977067220303976) (lf 1237015)) (node (lf 9076653868811560468630) (lf 12885819456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716439) (lf 117655261069390) (lf 16577716439) (lf 16577716439)) (node (lf 1103514964915290292) (lf 8707800026287440527368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 7084333437505344225310) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (node (lf 17114783983) (lf 7231862345302922264590) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 7231952417295469838350) (lf 1138821)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 86868935426078) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 828747553519894548) (lf 942147) (lf 942147))) (node (node (lf 13490069641) (lf 3408183) (lf 7674584207470803320854) (lf 13490069641)) (node (lf 130304812884133) (lf 900799098364952592) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1135023662652096552) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 138004548419692) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79724190736521) (lf 3244397) (lf 9076861023945032040484) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843385361) (lf 918834384776822838) (lf 62127843385361) (lf 62127843385361)) (node (lf 139654017630382) (lf 6051171642093026263048) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118208171532423) (lf 639043) (lf 8707908139066776682552) (lf 118208171532423)) (node (lf 105565532897460) (lf 139651667968076) (lf 105565532897460) (lf 105565532897460)) (node (lf 761883) (lf 138004682096667) (lf 761883) (lf 761883)) (node (lf 140204310192311) (lf 792723703766220812) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 792716007721582612) (lf 4630618117)) (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1144001175227334686) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130531059885998102) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740152582149) (lf 3522881) (lf 1062946279149895702) (lf 24740152582149)) (node (lf 11142328850567594819598) (lf 79172891181072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625468997) (lf 954857686519414828) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559497) (lf 3277173) (lf 8707745999584586399782) (lf 114910844559497)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 954868679756595264) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 8560027915313891016712) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 17046683715) (lf 8707908152260916215888) (lf 253979)) (node (lf 1564827) (lf 14362280022) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130504670667014152) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 8707691942095406694412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3293463) (lf 7674593213570546450452) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 1134986279256391696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276964864197) (lf 1008905279020367912) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3244369) (lf 8560036937906308562980) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 123155906297886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1135002771931119662) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1071971070926241872) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1243039678052057092) (lf 3506557) (lf 1062950678941237304) (lf 1243039678052057092)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 112158239735884) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 1098975075229401096) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302673) (lf 138549404860456) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 900806791724859422) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 16980484285) (lf 6124994650483552600078) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1122313) (lf 3309863) (lf 8560172037099036901396) (lf 1122313)) (node (lf 11068532857727317475340) (lf 9297969740255699828752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 954873077803057192) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3514795) (lf 9076626836764408348708) (lf 96217938911371)) (node (lf 7717969971) (lf 917544) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 9298023803242437673012) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 1108015258624950299) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10256632915856606773254) (lf 1335336) (lf 1071986465498316908) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 112163608428616) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510272597) (lf 138546787582030) (lf 6510272597) (lf 6510272597)) (node (lf 69827109511283) (lf 8707908112678497615880) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351717) (lf 105564055928896) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 747682759824424974) (lf 1843297) (lf 1843297)) (node (lf 17114718399) (lf 9076536752677232869390) (lf 17114718399) (lf 17114718399)))))) (node (node (node (node (node (lf 90117) (lf 16980385985) (lf 8560036925811680657422) (lf 90117)) (node (lf 88255274378863047984037892) (lf 117658683899990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 819741998834958366) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 936833944174329870) (lf 1843421) (lf 1843421))) (node (node (lf 40134926016521) (lf 3391789) (lf 9002947938064399990804) (lf 40134926016521)) (node (lf 130304007577771) (lf 7822239221555506102288) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047094345) (lf 112155421147176) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 101166881374235) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783713206245908618) (lf 3260771) (lf 9002893903664964468772) (lf 783713206245908618)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 44535523123217) (lf 98963563331636) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546515) (lf 12080930868) (lf 7674728341350577111096) (lf 10671546515)) (node (lf 66524816023605) (lf 13422690376) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510256201) (lf 123153356292192) (lf 6510256201) (lf 6510256201)) (node (lf 66528440148023) (lf 9076861008551869251592) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335431) (lf 3350935) (lf 8781532962685419290638) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 123154966773776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581247) (lf 954849989938020382) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3326265) (lf 7231871356900223533078) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 954842291477528592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 8053981224) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 135251742646390) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456911) (lf 3285391) (lf 1044931881714122790) (lf 11879456911)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 1008906379606097974) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695761) (lf 9076437670186895654920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659209) (lf 15033172003) (lf 9076861034940148318264) (lf 10134659209)) (node (lf 516139) (lf 983118) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 698139315229851656) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 7231871351402665394188) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 57727112241161) (lf 9297870661063897497616) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 918828887084204072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3260741) (lf 7674728322658879438870) (lf 95117487743115)) (node (lf 131403519221927) (lf 10603528222) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 819750797746552878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1044942876092203076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 3309943) (lf 8707800042780114944038) (lf 3422740499)) (node (lf 65424767508519) (lf 117659824472116) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933445) (lf 954868682172563520) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 7231871349203642138632) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 1008895937332641822) (lf 9076897076931306881104) (lf 34636696838159)) (node (lf 1400987) (lf 138553498501216) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 8707908114877520871436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 936845489449074708) (lf 2617434119)) (node (lf 15772016811) (lf 9371720687753653223440) (lf 15772016811) (lf 15772016811)) (node (lf 15503909065) (lf 954863182198259752) (lf 15503909065) (lf 15503909065)) (node (lf 7986815079) (lf 96768164585510) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3277145) (lf 936845490522816548) (lf 25840603766799)) (node (lf 106114751766673) (lf 11543085096) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 1008901982096457774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 1062977065811017832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408787) (lf 3473791) (lf 1044942877501489220) (lf 14295408787)) (node (lf 135802505322663) (lf 139650191573046) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1008918474234003532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 8707691939896383438856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843393) (lf 1008901984982138926) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 86869471985694) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 828747552983023628) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 8559964868217642598414) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 155655) (lf 139654889996480) (lf 828759097989333006) (lf 155655)) (node (lf 125906229502117) (lf 86871082516496) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9371765731446508404766) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 1130533258372415502) (lf 942181) (lf 942181))) (node (node (lf 9740205152082650513412) (lf 3408175) (lf 9076843000750429503508) (lf 9740205152082650513412)) (node (lf 103915728511141) (lf 7527136352371890192400) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 123151745400872) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 107763951951940) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3211625) (lf 8781587017975575740452) (lf 9346855575561)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 7379562420672666271798) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332299202606) (lf 792710509358055432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282224791) (lf 12886237248) (lf 9002893914660080746552) (lf 12282224791)) (node (lf 11511308765289750364200) (lf 13690847308) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1549291054145634376) (lf 9372081019704308629600) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 113039213253971786519593014) (lf 6124985642184786214924) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9076734911060837531662) (lf 1089541)) (node (lf 100617059360903) (lf 139647641436176) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 963857189729648670) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 1130537656821645332) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3522875) (lf 8781397859094644441110) (lf 11476787339)) (node (lf 1433647) (lf 1143993478645661712) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7379481350381815316524) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 936849887965347896) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 3457393) (lf 7231952430489609371686) (lf 97316510998665)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734800) (lf 100063612108854) (lf 123159329734800) (lf 123159329734800)) (node (lf 1657386792662138960) (lf 8559964864919107715080) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416376969) (lf 1335408) (lf 9002947964452679057476) (lf 12416376969)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 936845488912203788) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 57728185999369) (lf 819734300642836496) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 900815587817930792) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3457357) (lf 9076734915458884042774) (lf 112709673787525)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 918829986730311726) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1130534361507938372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 3187075) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 138550545711156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 1135012667536113728) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960965571011592206) (lf 100066497314856) (lf 9076897090125446414440) (lf 10551960965571011592206)) (node (lf 1548349) (lf 17046683760) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1071941932593037320) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 5534689832924518449166) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122439) (lf 3260709) (lf 7231952420594004721684) (lf 1122439)) (node (lf 24741897609229) (lf 9297942718657935556624) (lf 24741897609229) (lf 24741897609229)) (node (lf 15436792008) (lf 100063611633704) (lf 15436792008) (lf 15436792008)) (node (lf 7986798631) (lf 882796796832153638) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789794827) (lf 3490139) (lf 1098975077108449316) (lf 43432789794827)) (node (lf 864788446912544912) (lf 12885426216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028331806735) (lf 7379517383576880857140) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 1099005862830047336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295670933) (lf 9664225296) (lf 1071971072335528016) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 116561118134336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 116555749425230) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513980628) (lf 8707745983091911983112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 319523) (lf 98966986227764) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1130517865075179532) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 6125057700878335901710) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 1071953477867782158) (lf 548875)) (node (lf 1026915284114751620) (lf 98965710602256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 918821190637289502) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 747682760227078164) (lf 942183) (lf 942183))) (node (node (lf 13490004103) (lf 3375413) (lf 792723704437309462) (lf 13490004103)) (node (lf 130304812916909) (lf 900799095546380304) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 1008922871206674472) (lf 14027399305) (lf 14027399305)) (node (lf 108807751488355205487820872) (lf 127555161251944) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023080250851340) (lf 3342697) (lf 8781695104366632828964) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 900819986267308086) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144045712696983726) (lf 8707493781512778776584) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429905047) (lf 13690830915) (lf 8781587028970692018232) (lf 14429905047)) (node (lf 12416639157) (lf 13691125836) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 11812429947) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 8707529812508821061644) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 9076861011850404134926) (lf 4630585349)) (node (lf 1035923583015338118) (lf 6641539514444890226704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 9298167906335885885470) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 828747553654112278) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3440961) (lf 882802294054748182) (lf 1155085)) (node (lf 11142112669538808283150) (lf 9371900831738748370960) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 7084360466799689891884) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1062950677531951160) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559501) (lf 3178869) (lf 9002839861568947552294) (lf 114910844559501)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 900825486644019264) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 6789140484234552836104) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1515657) (lf 16912769148) (lf 9076843027138708570180) (lf 1515657)) (node (lf 2056381) (lf 139652204838996) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 96767426232328) (lf 2056403) (lf 2056403)) (node (lf 8121131065) (lf 1098975075497836556) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 792724803814735892) (lf 13221798021)) (node (lf 1400875) (lf 954842291477217296) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1144009971319816232) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1130517866685792292) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 3457359) (lf 6789149506826970382372) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 10603839518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1008901980485697582) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1130531063778312272) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 882806693846089784) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1144024264971583560) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 1044931879700856840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095695) (lf 10939662376) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 783713199668396062) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1107970729612066824) (lf 16980353237) (lf 16980353237)) (node (lf 16980549869) (lf 6789068429939049660430) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 8781478922788425629716) (lf 11208417415)) (node (lf 59926403915789) (lf 810727102998806544) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436791942) (lf 105561169854504) (lf 15436791942) (lf 15436791942)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 8560118002699601379364) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 14227767336) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 864790089736650804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1130534364192292972) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 918813493921603600) (lf 1071984266475061352) (lf 30238650327059)) (node (lf 1515577) (lf 12885884992) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 123152819290190) (lf 14967038103) (lf 14967038103)) (node (lf 9298262528114529304756) (lf 8781587002582412951560) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 100066497855542) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 8264925058224903012382) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1130533258238197772) (lf 17114587351) (lf 17114587351)) (node (lf 17114783967) (lf 7674584203072756809742) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7674674275065304383502) (lf 1204357)) (node (lf 30239724216359) (lf 112159850332176) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028280) (lf 86869472296990) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 1130504671472320532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900799099506311300) (lf 3424567) (lf 8560027923010472411158) (lf 900799099506311300)) (node (lf 130303739076749) (lf 918813494055895056) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 117655797940264) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 130853696135278) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731956877) (lf 3260781) (lf 9076870031144286797860) (lf 9731956877)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192721) (lf 1008906378532208694) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983726) (lf 6124958618387998687240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782210711) (lf 14228414548) (lf 8781695115361749106744) (lf 118209782210711)) (node (lf 516157) (lf 14227767374) (lf 516157) (lf 516157)) (node (lf 778315) (lf 698134917183275016) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 7231862344203410636812) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 7231799298206673846292) (lf 2483200005)) (node (lf 22542605918217) (lf 711647911196475408) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 1134993975838441502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1062934734277804054) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3547567) (lf 1071953478404653078) (lf 42334217707533)) (node (lf 97318524510375) (lf 1143993478645940240) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 94566053969964) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 1130537659237564472) (lf 15772246187) (lf 15772246187))) (node (node (lf 14027202705) (lf 3309941) (lf 8781532975879558823974) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 105560633098304) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 89620801191966) (lf 9003056057440805912656) (lf 1302683)) (node (lf 2056383) (lf 138552827412566) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 882790748243132424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8560172032700990390284) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 8560036929110215540756) (lf 1543577607)) (node (lf 11745468587) (lf 1143993478645350416) (lf 11745468587) (lf 11745468587)) (node (lf 954875284611965060) (lf 98964099989544) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15369543845) (lf 1130533259848810532) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 3293521) (lf 8707610890496253411364) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 10604118046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 954858786567913518) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1130534362313244752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039680132456466) (lf 3539325) (lf 1071957878195994680) (lf 1243039680132456466)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 1144026463994495052) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187076642734132) (lf 1107982274484158472) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1581215) (lf 139646432993320) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 918821190502776862) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 738675560435449868) (lf 6510338135) (lf 6510338135)) (node (lf 16980353213) (lf 792716007318929422) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 22541129293831) (lf 3326247) (lf 8707745989688981749780) (lf 22541129293831)) (node (lf 11068532865973856059404) (lf 9371756716550672252944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 963880277192015912) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 1130534359494672422) (lf 2023655) (lf 2023655))) (node (node (lf 96217938911367) (lf 3539297) (lf 7674728330355460833316) (lf 96217938911367)) (node (lf 12282405043) (lf 983080) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 900818889574252596) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 1108015261108060268) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777031044682629126) (lf 11544059948) (lf 1108015262517346412) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 13422411848) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120885333) (lf 139646433427534) (lf 8120885333) (lf 8120885333)) (node (lf 66528440377399) (lf 8781695088973470040072) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 29140078370853) (lf 105560633008192) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7822230222052832739358) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1130494775464869902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 792724803412082702) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 17047716064) (lf 8707610878401625505806) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144037461594194016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 1843409) (lf 1044920335231418382) (lf 1843409) (lf 1843409))) (node (node (lf 9740061023700435124228) (lf 3457325) (lf 9076734914359372414996) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 8264961079325340647440) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416009) (lf 954875276826345512) (lf 5436416009) (lf 5436416009)) (node (lf 62129454227529) (lf 101166882185272) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783713206245908614) (lf 3309923) (lf 9076680879959936892964) (lf 783713206245908614)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192783) (lf 98964100202548) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 1130538762775740532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 12080144436) (lf 8560172056890246201400) (lf 12282159251)) (node (lf 66524279119913) (lf 13422755912) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120967253) (lf 1144037459111051360) (lf 8120967253) (lf 8120967253)) (node (lf 69826975260727) (lf 792711609138135052) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204363) (lf 3449251) (lf 8560226076996030562318) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 9664593936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557171377) (lf 954849990474891294) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3359035) (lf 7674593214670058078230) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 79172354031632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 138546787516456) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 138005219508342) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940559) (lf 3342703) (lf 1071953479478394918) (lf 14026940559)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1008906380142968886) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577312605488510992464) (lf 792714907404632072) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416376981) (lf 15033720928) (lf 9076897063737167347768) (lf 12416376981)) (node (lf 516123) (lf 16912449614) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 7674593209172499939340) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 792723704303091732) (lf 11074084997)) (node (lf 31338833158153) (lf 9371657637358869921808) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 94563234840616) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3293509) (lf 8560172038198548529174) (lf 112709673787531)) (node (lf 105015240155279) (lf 94568603549726) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 864786791201767470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722662957) (lf 1130531062973005892) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570224147) (lf 3342711) (lf 8781587019075087368230) (lf 5570224147)) (node (lf 65424767508503) (lf 123157382692916) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 963875881427320896) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 7674593206973476683784) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 52228882882575) (lf 89620801781790) (lf 8781713156148537688168) (lf 52228882882575)) (node (lf 2056363) (lf 139653010145376) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130531058946473992) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 9003056020057410568204) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 1044931880506163220) (lf 9597689991)) (node (lf 15771984011) (lf 783705505234534416) (lf 15771984011) (lf 15771984011)) (node (lf 14430052487) (lf 963870381587218472) (lf 14430052487) (lf 14430052487)) (node (lf 7047274535) (lf 138000521805862) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3293529) (lf 1044931881579905060) (lf 43432789811215)) (node (lf 864788446912544912) (lf 11677319208) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 9298167915131978907694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130533264412213352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 3506559) (lf 1071964475265761348) (lf 117110136283283)) (node (lf 135801968320663) (lf 109964048269376) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1008918474770874444) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461493) (lf 9002839845076273135624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075601) (lf 819754099167117364) (lf 15101075601) (lf 15101075601)) (node (lf 1135012671898681516) (lf 1134993975837786142) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 1130504670935449612) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227967) (lf 8781325797102559870990) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286727) (lf 17047486656) (lf 882802293517877262) (lf 286727)) (node (lf 125906229436549) (lf 9664004112) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 864777995108745246) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 1130537656418992142) (lf 827459) (lf 827459))) (node (node (lf 9740205152083120300038) (lf 3457327) (lf 9003074038853966594068) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 864770298527350800) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 7516831784) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 138001864065092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 3228009) (lf 9002947946860493013028) (lf 44531361898509)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 7822284278442500816950) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 6789032397843495747592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 12885450816) (lf 9076680890955053170744) (lf 14429708439)) (node (lf 11511308769138242404392) (lf 116561923440716) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1549304248285167688) (lf 138546787582064) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 113038991888536552793096246) (lf 792714907673067532) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8707908115977032499214) (lf 872488965)) (node (lf 127005875364007) (lf 711647908646338576) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526449) (lf 9371909846634584522782) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 747682760361295894) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3350935) (lf 9002758787979561713686) (lf 13624270987)) (node (lf 25841409253391) (lf 954842293356625936) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 7527055302971760164908) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1130517868027969592) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3482023) (lf 7674674288259443916838) (lf 114908697043081)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329702032) (lf 1135007169977974838) (lf 123159329702032) (lf 123159329702032)) (node (lf 1657386792527921232) (lf 8707538817509052563464) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1220745) (lf 917571) (lf 9076734940747651481668) (lf 1220745)) (node (lf 1548467) (lf 14227996756) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 1044931879969292300) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 8560027921910960783380) (lf 13221601413)) (node (lf 10920940896786378440740) (lf 864770297587630096) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 117111478853765) (lf 954858784151683112) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3490125) (lf 8707908120375079010326) (lf 112711552868493)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 918829989012013102) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1130537660042870852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 3219847) (lf 9003056034351061729318) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 109958679609416) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 828759097586679816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399830) (lf 109955995164712) (lf 9076870070726705397868) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 16912449656) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130534357481406472) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 6051198666989325418510) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 7674674278363839266836) (lf 10134610055)) (node (lf 59926403964965) (lf 9371729694952907980816) (lf 59926403964965) (lf 59926403964965)) (node (lf 14362935430) (lf 1135007169977434152) (lf 14362935430) (lf 14362935430)) (node (lf 16040927463) (lf 1130511269750145062) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3162463) (lf 1107982276363206692) (lf 43432789794823)) (node (lf 105564995960976) (lf 13422362664) (lf 105564995960976) (lf 105564995960976)) (node (lf 12322920488879407095882) (lf 8264961099116549947444) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1135037413930401964) (lf 1130537662458789992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136283269) (lf 89619861667856) (lf 1098992670099800144) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 117660629778496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 116556286296142) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980596) (lf 9076680864566774104072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 98964100112436) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 774706005379743774) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424395685918) (lf 1044920335097200652) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093884496544902398014) (lf 792723703900438542) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 1098975075632054286) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 100065222246416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702584) (lf 918821193455861790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 1130494775867523092) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 3391797) (lf 6789140491931134230550) (lf 110510650499205)) (node (lf 130304007577741) (lf 7822320286348798918672) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 116555749425192) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487820840) (lf 138004279984232) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1225023080250851336) (lf 3178861) (lf 9003056033251550101540) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 11543642156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 900819989085880374) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 8781280757807751200776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 639011) (lf 9002947957855609290808) (lf 118208171532435)) (node (lf 12953526455) (lf 13691191372) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 138002668584987) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 8781316788803793485836) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 6051207677487115059220) (lf 1409392645)) (node (lf 1035927981061849222) (lf 6715326490739862650896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 86869472575518) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740152582155) (lf 3473729) (lf 936845489583292438) (lf 24740152582155)) (node (lf 11142328842320922066958) (lf 963849493148254224) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 9297969755648862617644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879456905) (lf 3195253) (lf 7674728331454972461094) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 918839882334961728) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 7231862342004387381256) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165137297544) (lf 16912449603) (lf 9003074065242245660740) (lf 101165137297544)) (node (lf 1564851) (lf 123159664394326) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 138000521560072) (lf 1728667) (lf 1728667)) (node (lf 8121032761) (lf 7231952416195958210572) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 6789149498030877360148) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 79172353720336) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311429) (lf 819754091852234792) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 1044925283906158628) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 7231871364596804927524) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 116558836432926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 95665028448302) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630434348) (lf 1062963871671484496) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1220629) (lf 3441021) (lf 936849889374634040) (lf 1220629)) (node (lf 135802505339063) (lf 12214452278) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 1008918473160114252) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389300) (lf 1062946278210371592) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14966579343) (lf 7516741672) (lf 14966579343) (lf 14966579343)) (node (lf 8389107765) (lf 819741997224230942) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130538755527983112) (lf 16980353229) (lf 16980353229)) (node (lf 16980549821) (lf 8707529813608332689422) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1237127) (lf 3227943) (lf 9002839851673342902292) (lf 1237127)) (node (lf 11068316684945203691532) (lf 7822230214356251344912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 918844280247222312) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 3473761) (lf 8781478931584518651940) (lf 96216999387275)) (node (lf 3557187603) (lf 14362001448) (lf 3557187603) (lf 3557187603)) (node (lf 12322920488879407095822) (lf 8265006135112823734324) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826572574827) (lf 1099008061853302892) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832446984211) (lf 10940039198) (lf 1099005864239333480) (lf 47832446984211)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650839) (lf 123153356161102) (lf 16577650839) (lf 16577650839)) (node (lf 1135041811574325428) (lf 9002947931467330224136) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 105564055650368) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 783713204097630238) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1130537656284774412) (lf 14967038111) (lf 14967038111)) (node (lf 17114783935) (lf 8560027918612425900046) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8560117990604973473806) (lf 1335429)) (node (lf 30239724199943) (lf 9664315408) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011896) (lf 1134993975838097438) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3178809) (lf 9076536757075279380502) (lf 1138699)) (node (lf 130304812884109) (lf 918813496337596432) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249731208) (lf 123152819290152) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807751488355205353373736) (lf 138004682637422) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 97316511015053) (lf 3309933) (lf 828759099599945766) (lf 97316511015053)) (node (lf 134702591025331) (lf 98967723868206) (lf 134702591025331) (lf 134702591025331)) (node (lf 101553901350691461298487368) (lf 100063611830326) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 792711608869699592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 14227767363) (lf 9003056044246666379320) (lf 118209782145159)) (node (lf 499763) (lf 14362001486) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1130480481410842632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 7674584201973245181964) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 7674521155976508391444) (lf 4630683653)) (node (lf 57727112241189) (lf 7822131135164449013776) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 1144001175227400222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130533258909286422) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887652990688889487364) (lf 3178821) (lf 1098975076168925206) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 1134986279257047056) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130538758749208632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638247921714299016) (lf 3162487) (lf 9002893904764476096550) (lf 7674638247921714299016)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 105561169969216) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 783715955963707422) (lf 9076843033735778336848) (lf 1269907)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130511267736879112) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8560226075896518934540) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8707610881700160389140) (lf 2617319431)) (node (lf 11611234443) (lf 774698305979777040) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878649892996) (lf 1135006070465789992) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 1130534359360454692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3424597) (lf 9002758795676143108132) (lf 1171471)) (node (lf 8781505959233624260750) (lf 10604183582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 8265105211006091182126) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1130537660848177232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 1098979475960266808) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 12214730806) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 954875278705459276) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 7231952413996934955016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843359) (lf 810742501865848876) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 954849988058611742) (lf 16980123837) (lf 16980123837)) (node (lf 6510338127) (lf 1130494775330652172) (lf 6510338127) (lf 6510338127)) (node (lf 139104664527037) (lf 6789077437138304417806) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40133315338247) (lf 3457321) (lf 8781532965983954173972) (lf 40133315338247)) (node (lf 11068532865973856010252) (lf 7084369458605781860368) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7047028805) (lf 109959216431144) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 8560172045895129923620) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 16912449576) (lf 12148170899) (lf 12148170899)) (node (lf 44535523155985) (lf 918833285265195060) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574767) (lf 1108015258960576620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965458) (lf 11543273516) (lf 1099009162774216814) (lf 10256777044239291965458)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272585) (lf 116556286525524) (lf 6510272585) (lf 6510272585)) (node (lf 69827109511271) (lf 9003056017858387312648) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 55528894308389) (lf 123156241842254) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575607) (lf 810734802398773278) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 96767426281486) (lf 15101321425) (lf 15101321425)) (node (lf 17114833121) (lf 6789149494732342476814) (lf 17114833121) (lf 17114833121)))))) (node (node (node (node (node (lf 286725) (lf 17047716032) (lf 8781397854696597929998) (lf 286725)) (node (lf 88255274414894044026257412) (lf 8053981251) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 819742001116659742) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130531059349127182) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 3522861) (lf 8707908119275567382548) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 819734305072136208) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 112157702848552) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 101166881923128) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 783713206178758790) (lf 3342691) (lf 8560226089090658467876) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 1008905280631341108) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834670) (lf 6051162634893771505672) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14429642899) (lf 12215148598) (lf 8707746009480191049784) (lf 14429642899)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120868937) (lf 1135030259722158176) (lf 8120868937) (lf 8120868937)) (node (lf 69826975031351) (lf 6789041407241773760524) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8781587005880947834894) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 9664659472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559217) (lf 9298113863140357341214) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3391803) (lf 8560036930209727168534) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 79172890902544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 139646433361960) (lf 15772246155) (lf 15772246155)) (node (lf 15638249672) (lf 882806692436803640) (lf 15638249672) (lf 15638249672))) (node (node (lf 114910844559503) (lf 3375473) (lf 1098975077242667046) (lf 114910844559503)) (node (lf 134702859493557) (lf 11677581358) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008921229187940496) (lf 9298167919530025418806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662171752) (lf 8707529810309797806088) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237129) (lf 15033172035) (lf 8560226106682844512324) (lf 1237129)) (node (lf 417835) (lf 17046683726) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 698140414741495816) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 9076545758776975998988) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 6789140490831622602772) (lf 13221568645)) (node (lf 57728185999397) (lf 783705503087001616) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 954857684640038952) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 96768030367780) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3342661) (lf 8707745990788493377558) (lf 112711552835723)) (node (lf 131404458762415) (lf 95668115193886) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 7527172397661583638574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1062957274601717828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3424633) (lf 9002947947960004640806) (lf 10134659219)) (node (lf 65425170161703) (lf 12080513076) (lf 65425170161703) (lf 65425170161703)) (node (lf 7852433477) (lf 1008911877701107776) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159669) (lf 8560036922513145774088) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 52231030431767) (lf 94568939094056) (lf 9003074085033454960744) (lf 52231030431767)) (node (lf 2056347) (lf 983152) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1062934733338279944) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 9076842996352382992396) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 1071953478270435348) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 783705507516235792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794311) (lf 1008906378532012072) (lf 15503794311) (lf 15503794311)) (node (lf 7986864231) (lf 828753601303609382) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863553039) (lf 3342681) (lf 1062946280089419812) (lf 43433863553039)) (node (lf 105564995961004) (lf 12080021544) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 95665565597742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 1071984265065775208) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147925125) (lf 3539327) (lf 1044949474571255888) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 112163071557696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 112158240014412) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 7674728314962298044424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188507280) (lf 1008905283517022260) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 1144001175226744862) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1130511268005314572) (lf 8523604047) (lf 8523604047)) (node (lf 69826438225983) (lf 9002686725987477143566) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 548871) (lf 16913268928) (lf 936845489046421518) (lf 548871)) (node (lf 810742502000967812) (lf 94567664025616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325151) (lf 864777997927317534) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 1130538755930636302) (lf 827427) (lf 827427))) (node (node (lf 9740205152083120300036) (lf 3506479) (lf 9076861015148939018260) (lf 9740205152083120300036)) (node (lf 130304007577765) (lf 864770301345923088) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 8053702696) (lf 13490495625) (lf 13490495625)) (node (lf 62129453998121) (lf 114361021718608) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3260777) (lf 9076734923155465437220) (lf 44531361898505)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 7674476113383164837896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159239) (lf 13422362691) (lf 8560226100085774745656) (lf 12282159239)) (node (lf 11511308769138242388008) (lf 117661435084876) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1549304248956272712) (lf 139646433427568) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204310421719) (lf 6789068428839538032652) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 8781695092272004923406) (lf 1409359877)) (node (lf 127005338427527) (lf 6346391609265000529936) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581241) (lf 1008893185466564638) (lf 1581241) (lf 1581241)) (node (lf 1990819) (lf 1130494776001740822) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3375425) (lf 9076545764274534137878) (lf 13624500363)) (node (lf 34637770711055) (lf 954842293893496848) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 7822203208151649861676) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1044936279022436408) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456909) (lf 3539313) (lf 8560118003799113007142) (lf 11879456909)) (node (lf 134702859460773) (lf 11677859886) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1144014369366933558) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 6125057697579801018376) (lf 1990771) (lf 1990771))) (node (node (lf 1515669) (lf 1335416) (lf 8707908145663846449220) (lf 1515669)) (node (lf 1548459) (lf 14228062292) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 747682759421771784) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 1062946278478807052) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 8707601874500905631764) (lf 11074183301)) (node (lf 10920940896786378440712) (lf 918813493921382416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125907571875973) (lf 95665028186152) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3539277) (lf 9076861016248450646038) (lf 112711552835717)) (node (lf 105015105872015) (lf 109961766567966) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 918829989548884014) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630988) (lf 1130538759554515012) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 3375485) (lf 9076843010646034153510) (lf 14161207443)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 109959216480328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306044981) (lf 882802293115224072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960982613777399822) (lf 112161125400616) (lf 9076897092324469669996) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 17046683768) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1098963530357309448) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 6124985643284297842702) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8560117993903508357140) (lf 11208351879)) (node (lf 59926403964941) (lf 6715425569931664982032) (lf 59926403964941) (lf 59926403964941)) (node (lf 15436677254) (lf 1144014369366392872) (lf 15436677254) (lf 15436677254)) (node (lf 16577798375) (lf 936839992360697894) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3318163) (lf 7231952429390097743908) (lf 43433863667727)) (node (lf 105564995944592) (lf 13690830888) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322848423588720623630) (lf 7379562419573154644020) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9298226494919463764140) (lf 1130538761970434152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 918813493921341456) (lf 1107999869354557520) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 1008923970718318670) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513849524) (lf 8560226073697495678984) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 417827) (lf 1135006073083625524) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1130531059214909452) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 6789140487533087719438) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1107982274886811662) (lf 1106053)) (node (lf 8412526040113556504708) (lf 105562780467216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1008893184392675358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 96767426330644) (lf 843811) (lf 843811))) (node (node (lf 13490004101) (lf 3359031) (lf 7231862349700968775702) (lf 13490004101)) (node (lf 103915460010125) (lf 900799097828081680) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 116556286296104) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 129754184507500) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250834952) (lf 3195245) (lf 9076843009546522525732) (lf 1225023080250834952)) (node (lf 93091568025198314593337380) (lf 11543707692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 9371846809433940754486) (lf 53331750363153) (lf 53331750363153)) (node (lf 139654017663150) (lf 9076428662987640897544) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118209782145171) (lf 1335374) (lf 9076734934150581715000) (lf 118209782145171)) (node (lf 12953526453) (lf 138552156323916) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 129752774959212) (lf 1007709) (lf 1007709)) (node (lf 140204310323383) (lf 9076464693983683182604) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 6124994653782087483412) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7084261372214724771856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 1134993975838375966) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1044920335768289302) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217674763) (lf 3506497) (lf 1044931880640380950) (lf 42334217674763)) (node (lf 11142328850567594852366) (lf 1008885489422041104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 918828890037256236) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1071957876786708536) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940553) (lf 3228021) (lf 8560172046994641551398) (lf 14026940553)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 918839884616663104) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 7674584199774221926408) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 17046986878) (lf 9076861041537218084932) (lf 1269787)) (node (lf 1564843) (lf 14362214486) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 828747552714588168) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 7674674273965792755724) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3277079) (lf 7231871355800711905300) (lf 1105927)) (node (lf 7181033515) (lf 79172890591248) (lf 7181033515) (lf 7181033515)) (node (lf 125908377182341) (lf 954862082686615592) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 1130531060825522212) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 3539279) (lf 7674593222366639472676) (lf 918828891648401546)) (node (lf 8781442908838841073806) (lf 117658348077086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 95665565319214) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623227781164) (lf 1130533262801600592) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1243022085866012676) (lf 3473789) (lf 1044936280431722552) (lf 1243022085866012676)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 112157702864972) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582258228) (lf 1071953477465128968) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 8191210140077751713934) (lf 10939727912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 864777994169024542) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 698136016963354636) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980484317) (lf 6051207674188580175886) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1368199) (lf 3260711) (lf 7674728321559367811092) (lf 1368199)) (node (lf 11068532865973856059428) (lf 810727105817378832) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416069) (lf 109956397858856) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 1062940781927301158) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387271) (lf 3490145) (lf 9002839860469435924516) (lf 96216999387271)) (node (lf 3691405331) (lf 15033172008) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 864790092555223092) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 1130537662727225452) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447049751) (lf 10603749406) (lf 1108013063494090856) (lf 47832447049751)) (node (lf 31339772813353) (lf 139650862661696) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 8053981262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 9076734907762302648328) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 783713204634501150) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130538755796418572) (lf 17114587295) (lf 17114587295)) (node (lf 17114718431) (lf 9002749776382260445198) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 9076626824669780443150) (lf 1138823)) (node (lf 56628540203047) (lf 116557896908816) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 1144001175227056158) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 1130517865612050452) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3277113) (lf 792724803948953622) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 918813496874467344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 123153356161064) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 134152231018612) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015049) (lf 3162479) (lf 882802295128490022) (lf 97316511015049)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 954863184077553718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 6789041405042750504968) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 14362632278) (lf 9076843020541638803512) (lf 7896026205551422750854)) (node (lf 499755) (lf 15033172046) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 698136016694919176) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 8560027917512914272268) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 8559964871516177481748) (lf 4630814725)) (node (lf 31338833174537) (lf 711647913478176784) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 9372080983420424912926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797105876965343236) (lf 3195205) (lf 1107982275423682582) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1143993478646005776) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 7379517380278345973806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 936856485035114564) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3252619) (lf 9076680881059448520742) (lf 1204243)) (node (lf 1499191) (lf 12080234548) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639890) (lf 7896161332227578953792) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16309182643) (lf 792724803009429512) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 864780749256523806) (lf 9076861048134287851600) (lf 1269899)) (node (lf 1466523) (lf 15033303136) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 936833943771676680) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 9002947933666353479692) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 828759098391986196) (lf 1543626759)) (node (lf 15772000427) (lf 7822194185559232315408) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276696404100) (lf 900819985864507432) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 1130537657895387172) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204107) (lf 3178841) (lf 828759099465728036) (lf 17043571204107)) (node (lf 106114751783085) (lf 138549069316126) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 963865985285799982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1107999867945271376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243039680132456452) (lf 3383707) (lf 1107986675215024184) (lf 1243039680132456452)) (node (lf 135801968418983) (lf 12214796342) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 954875279242330188) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 7674674271766769500168) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1581201) (lf 918828892922937388) (lf 1581201) (lf 1581201)) (node (lf 12685058221) (lf 1008893184392364062) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 96767426265100) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 7231799294908138962958) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 8560226080294565445652) (lf 22541129293829)) (node (lf 97318390292645) (lf 7527091316375616405520) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 1135017065582231592) (lf 4899512329) (lf 4899512329)) (node (lf 1892519) (lf 1130537658029604902) (lf 1892519) (lf 1892519))) (node (node (lf 711647915559436422) (lf 3195235) (lf 8707745998485074772004) (lf 711647915559436422)) (node (lf 16308936883) (lf 17046683688) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 9298077846437966217268) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 1130538762238869612) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256777044238822162438) (lf 11678277678) (lf 1108016362028974190) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 117661166649416) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967255) (lf 1135023662652325972) (lf 8120967255) (lf 8120967255)) (node (lf 69827109511255) (lf 9076842994153359736840) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 55528894341157) (lf 963886879429279828) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9297969747952281223198) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 828747553117241358) (lf 1843423) (lf 1843423)) (node (lf 17114833089) (lf 7231871352502177021966) (lf 17114833089) (lf 17114833089)))))))
set_option maxRecDepth 524288 in
private def p36641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4803900911fa401489fc4d10a5113560d482ab067e015c0e882c901fe49fc95f924f003200940cf85730aea15bc26a848b08de187422e84d1099e16ec73d8e691cea3a0473c87b511f9135689d8e6d225644dc89f85bb0f6a23f4300913909aa14aa970d11f1cc63fec732848b03a203fc93f846f08da006430e85730ade117422f85d10b754b7e19f92dd80ae49aa92ac00b0002495296dc94d10994b664a5891ea5af0f640f3493b903e24ea96ac699040a4b2c48552d3891611ba968c65b00a6117247ec667001e003431a871d0d5a1a64484881311fa247c30d87850e0d4b3e47788c4a59b017402d80570222429495f90a70f6a01ec03e8549256a234c2b390ab259319dc23941c983920cfc088805b00ba015c96492cd25024292966c1a10352044403e810900ba016402b92812002416489681d101fa00940cf85670aea4ad43d69148a5930cfc0e492c900b6017402c805725023f64084810303b60bb484f52c9834206a496452b58a92002c00092b4a4ab057492a858ca597253443452c980ae4a0403d807d0212017402c8057001e000495f92c51f9e3ff480185490c721ed44698441200e22fc33b881708e62384963c5670b194b160e88102a5871cd43d052c180f601f402d805d0f6a234c93e886f0a8e12f484890ad215207c40278655051e0cc410b52bf89224af6338846ea57318e4007800b0002152440d844090df198431c800d000249f434c80bb1226080c411c82310dd02c60df80b0a56f0a3c17752a7a00e152446942bf857e0aec1e45279a4f21102469c00f000218e433087b52571072619f81c911a64a9c08481dd0a55234e088807b00fa016c02e805911a63f840d081a9256e015c007800108da11bc2ba865f0cfe19c482c9149228215243d492bb8c724ae634c925108814ade21c811100fa017403c80570016000424e867108e6159c2ba926b20b244b48a485490f5a4ad62c688e125672534426815891a7017402b88d2a55f1814084852aa55718140f348e39246238a953c605254d49fe05680fe8393072419f811100b6017402c805724fe4ac495792ab1fc33f8416090a4a557074495552afa55e42d2958c07b00fa2bb40ee84ab00f601f402d805d00b2015c007800125624acc9358fd90592124485590a70c7249f4330843f0f5e22fc8568817101e242c3e986970e3a42a2959c07b00fa017402c805703a206340d4926b1ffa124423990030cbe1ed492952b180b6017402c8057255e49ac84f52af83a206349418ffaa55b1f4c407527f88720cfc088807b00fa0424059805d00b2015c9538aed24fe148425280ff255749ac80052a98cee19fc16a52a783924a4608481e690bb4a4442e52a58de60b62951c4ef250f49944315263a4c621728fec6730469234e9359120905b07cc11a47cb8f761f2a0e4c1db250e044403d81c8904f47f446941c983c6016402d8ac315ee06e40e485e110ba218c416882711e2234c57884ef0b2a17ea950c7a90cc6494a943c07b250e0fa4575529f85823f7a94ec7c1046e19e433e87faa537427c94cc67f08dd4a5e33e8234a52b07cc11b529383ba2b32468c8d12523257c478528f82c605a4014528d8c561db2945c5d10ab94a2633d8472a50f076c1f98ac2a50b49842fd52838cfe11ca940c1f30cfe08da93fc5cd0a42138241ec93f107949f63309252a4f7257c468527982ba49de46192759246213a48cc93f123149ce39a876aa4e31734270526fa4ae162a92ad255109949b64a688bea4d707cc934c67f0469499e48c893f1181499641388d29107254c4415263905a23c42fd526192a223ca40dc8c31036213c0ac525f918a23bc436525d8baa139a92dc3db245949662c69257917e49564a688e0a3c3186c8f088bca4a7003c0008639087e1a64928c8bf129a242a927c1bb037e03fa926c74d07aa1f3a925c68d249307ec87252478d621ba2922c95d0e51490e12d82d48d5318743cf46a78d4e187435452418c4e18ac388523f8c3a187c388523d8df648d491dc72b12bb25744af8926a47305b422985649257209c4955237a3ce253a91ac7bd0bce1bec3f4523386e248c61de82dca45f07d40fb83c8a45b096c15251df8f7a1bec8ef522b90e2252c45e5229894a16ea913c7bf07c61b943ef52258d1a1caa907c3e9241d488e4138845022548869088414908f22dc08988299052211a90fc8b1112b254c44a521d819e082415351f3a3e61cb290dc2fb242948661e88b86a42f03942f491f0a42b096c1ef83c8a4271eec1c1874d082a1f34908c9511161483e179834ca41b195c22f520b90ce48264a588708e33476c20d47178e2e189438c520781ca47aa081c103003e0412902c8af0829480e4b388b9882a20ae41588b8912320ac44852018f7a179c3f751ff902623f430d51fba3f61fba8fec92d12c547ee4b1888d925a22328fcc40d07fe201a444c95f1111051e0a38028a3ef14cc2af51f58e521f448f9c92912a3254c4a851eb8f7a47aa8f8c1b907da10640e791ef915e47b64af885ca3d717a40dc86fb07f61fbc0e791e992ca219647c8864a3cf257c4ae51e587be0a828f1c90923c3252c47e51df87de179c3f791dd8832476e4ae895f115d4766282841d8bba17ea20dc41d0736106a8ebc1b90bc20fb40e651d58dfe1caa8e9c4a309bd474635e83c30b75) (ReplayFast.packedGroup 6 0x1b1c8fa4fe183e2011432c832b04293f2e028845a9a2f20c440bc015102e2052689c6b70951214603a8850923f17ec3f7886fa3ce23c2428c5752511207e2ba91249027455c3d691768a4f1ed43d4915e899f10343fd42bd8c76080a0eac1f303a90416940867f020a066c23941d586ae08d203ec43105d90036006811100b6017402c805700fa42d48528fe12071072640f885080fb003403d807d00b6017402c80571f96427c7ec92bf214e0724855867705921c5c237871509161ac485190a9097a4a843f890ae839301747e5800d00b6015c02c8fd9257e429c84f8109099e0af4082810103a602ac293891f001a016c02e80591f963f6402b8109057a04140ea81d30de6072403e881308de344c65f867b0e0a1fec68b481380b601740068fcb213e133c02c8fd900ae042415e81050a4e10ac08080ad257e429c059848b0f5e42b40ee880f102614aa15ec4cf00ba3f2c006805b00ae01647ec92bf214e427c16282bd0a4e21bc48fc42b1c5e38b43d487af215e42b41a88605101e1f541e4486f801a3f2c267805b00ba015c95f90a710de11bc33d87a9215d21be02d805d001a3f2c84f84cf00b23f64293842b00ae4afc85381090166122c85187af255e42b429092b1101e49fc409c7d324b9149e02e805b00ae4afc85387b52141133e02e8fcb001a016c02b80591fb24afc8538e2f213e38b40848813020a04040e981d5003202b42938fe3085621bc851848b099e11bc23685bb0c3a4b4a409c05d1f96003402d805700b23f6495f90a70cc2427c03d807d02120aac16285271fc610ac43790a3091644fc85486ad0e3a18d434e89091026247c38387e10c0a2032437c05b00ba427c03d807d021249f443784bd21224adc8544fe380ba016c02b92bf214e427c1b790a10cf611bc24590a325824b3481b452780ba3f2c006805b00ae4afc8538661039201ec03e8fe318be06bc24590370a4e428a7f1c05d001a3f2c02d90a100ae4afc853909f039201ec03e807918be06d424592c121453f2e7f1800d1f96015c02c805b1fca40e633f8fe783e608ca7f2c2c105863f927f1cfcb0cfe07cc006805b00b2015c7ed90bb05a208ca7e5c67f03e6015c1199039001a016c02c805705823f2c9358fdf1fc61ed47ee83590f523fa27efc4910d4d3f2e81c82c1001a01ec03e805b00b24b747f38359035e3fa47e58c7d0cce12442458fe31fbe149e2a485269fcf40e4160800d0cfe07cc03d807d00b6016403c8057257e11bc7f1848b0cc206d47ef852710de151c7eb8fe7009e19641988214a07319fc006805b00ba015c94d92bf08e6122c85b8567207242ca85cc33102dd40e6006805b00f601f485c87b521624ae40d79038a17319840f992530a4e21bc95a84bd0a8e424c81c90b9217a013c198865104294aee2a885550b754a9e2fc81e6a28f07cc3398232a24b0d9496150078f1a182c34c48d3804a03fa293c00f00024aea006d2df022201ec03e805d00b206a44698527200244b400687ad0f6a1ecc8a49141228e401633d86018c961a82006c1a903424164084800d0c013f3e18183c89cdf1744272460183a244b402b92c508e603fc16282c90c3a18a433d8671003200948a29141033e18041b490d705f60852006c1a9225a068482c81090ace4ad489a856f0ae6159c0e88e711cde015c96280ff24fe0af41648019004e16ec8a29005200e450c35e92e30c02003486b872f0cb618c4231845e8a4f06a496f805d00b2015c8928ffd0a4e1eb43da9009200615d49534527a5be016402e912503523ff40d08fcf25d6149a953c4910ce211c2293c05900ba37e46fd807b00fa042402b92bf0a4e11cc8018fff0cee4a9a975d2df00b2017489281a11f9e37e46fd807d0212015c2b392b50a4e3ffa892c8d308624492970c2fb06d1449608481d12555234e0d481a125be044403d807d0212017402c80572242447482992e10a924afc89187b511a64ad4892856725914ba61e88418a3c7478c8c787a9232d478e3da87ad23790036330800f001a1ab438e86350c36478c34d52e787c20f8c10b52df80ae4b7494fc67f2063064c239501d972a02ec58b48fd91fa40c43da901e91fb1eb43d4901c913f0f3c8ef47fb8f821fea26ac923113d072608881c909aa0cfc02d805d00b2015c47e90b5214a3f8494048fd867e042402d805d00b2015c94f90a31c5a3f64717848b08da133c237861d0cee19ec85590af227e42a447e81050202075400c80ad25bd4b4e299845e91fb017402d8057257e429c03d807d05561ea447e529f80b6016402b867f25024b4c94f90b2a5cb07c40298028a5bf117c96ac5330b750cbe190832f07911806186800d000219843da863b25a913560e4833f0222042402e805900ae13549408601258a4002300c33f250204249628fff1bf637e4293c48b08de11b430e86250ae615bc26785bb099212a400c845c899f1804267852689ab4b7c15581c9022201ec03e810900ba01640d081a909aa44d4890900120b244b40e882c9228a39c4737833f00ae03fc93f8019004a067c2b385730aea15bc8a485bb0f5a4014803914311fa4b8e8a09255891a4af2803c65309b21182802c5410aaa4954188914689ab06a4155807b00fa042402e805900ae4b8426a8fff1ffa122c03d807d0212017402c8057257e11bc80186770cf6)) (q (ReplayFast.packedGroup 6 0x43ec338894321ae438c11f90f100fe04247298e51260a230c491884f08561a84177864b221a151c9ec8399061206bc0d4904b270242629ecc35106aa0a029ebc14102fd4e060a0815c92874e1c03f81091ca639440f98673046608d420290e326f20aec88593af21f64f644a1835d27ae0f224a1d10f0cce394c728894308560d3c1e4829105dd250e84c910f0ad60cfc878836b0f5a0bec18193db118a22fc477894d128623843c6858d0e624e029edc43326be11049c0d10d0a824e029ecc67303e608cc15d82351ca639441b193d785224f4e21382eea70f04249c3805b00b2003484c8ff3279a3e729c3d3d30ce24e1a9eac10b21c64f447f953d381164ebc87d86711062253445f935f0c0244329e8c2c1228d4f3e3148028a79b074496053cb917e2534418808aa7931924026848d278f137422e53c589b613342dd538780664e1a9e1c56d0b754f060d7808b005e412a9dfc04901a54ef64a688bf26bd4eee0d2904aa7731f4c40353b78ce24eda1b1c35f06c60f229dbc6330d414e9e9d39106a76b123435153a980b64ea29d9c8ad12894ec64a688ff0c354eae33786a0927724ec462493d929624f29d3c671275e43ec01993ab21ae0174350864b274e44329d5c67127554ebe33893ad891a32d29d5c1f30466438c1608ff300b24dfc326864b21f644349d4c033274f4d7c9d2d2df010d4e8e2ac832d0ee14e86052811d02014e7e002817ea73b19c49cdc6490d414bd60f5805d011f19ac97a408d811a0004047539986b208d29cbc433006611029cac6b10e294e4e3368714a6c34d8437353918e6a1f4c3b5538f834a4262982c433006611049af8549260a4434196904aa71b07ac11382210cd20aac885938b8fe21c5a9c4c1af20954e1e87d848d08dd4b7e96f88bea70b00cc9af5305806611049af8541221a192c982538383d619ac1a48226a703192c3b8537f8ce61a829bec67303a94dee0f58341044e21c44a5882f01194de61619146a6ef01440da537586120e2a9b5d36b00d63cda9b5d36b048601dc86b536b89124daa9a5d34b10f54dae884805700ee01d486b90990cca4dd4825802f26d54dd69b89373835e43c29b8c66506821ed499e92dd26cd4dbe121866526d7022c41b8835115a23bc48988790d2e1c749b5910a85030a4414083c8a6db16ac26f536b83d6089c9a68225067e443c15593658cea1fc49b292fe887f0a5406a84ab09ba43ec019843ea6d3005c00f8635221218e414a90fb09ba03529b3c6350d314d96315871aa6c71ba49b0c62b0ed54d7e21986430a8e110295cc48f25714d761848770a6b701dc94c53598a6615da9abc7350cae18c29aac1ad20954d4e2a48440a6a3016c0bf800501154d3e02492fca69b0d2499e534b915a244c34a53498f6a1ebc878832d22194d1e018802d1f394d16488808b268723bc41a436f8cf601ac238436d86da0ed41b741198082046498446a58c961a929a0c05f013e005289fc1e9227d4cfe3b582ff0de14cf60f59332a67707ac1a18241044e4b7434d533990ea210e49f8842a66f07ac11f8225266b4ba404553338cca018c113533183d605041a0822702fe4cbe43b932d9246215a19ec07108dd0ce619e83ad067149a603b9268a6570634994c5f50aed32d6326869e996732d467c83d7196532d61e883cd079e32d23c5c6630c6e1cc43498909129624f43c5477583e2012c107476f81ca039c5e946f18eea18843b746ed8de2187c37653278a42173427453258f76172405d90a90d9a09ec4ab8885925a2212443c8bb110d4c8e12a82b6a643196c10b45538aa616ea98fc0a501a14c7639a876ca6371cd432b876ca63310141b353178c5e00a2989d19526264c5a988c50926214c5e8ca918ea62b194c26e86f0a6271ecc8dd5193a31e464c38e9190a623039c37f90269aab142428d85131aa947ee15b87bd23f54c3e45689129f8b1ed43d98fc4840707a401b8273040546563da87af23294c3639a92fea617029407e5309814a0352983c7c10f7e2022982c7350ee145ae8b4916b0e3a459a981c67d046d131e1ff84c6a60345b43d791669293040412e80a5054d22ae4b383a9117622aa44dc94911354bfe33a87f10f3d4bf605280d2a5f706fc06952f98a6a1d0249ac94d12694b0605280fe90274b048b345278a4e204a97bc1f504ba00a297ac343044d0b1e16387f90e254bce3d787b523494bc6164811f05d94bbe4358939924624e2976c2fb07914bae0f986790c614ba6904882ea5c74b8c53c874b14e94b8e3a68751156121a6044886925bf253441852dda412242246dc8ef11b5234e01088d2a5a747e4966c25b05a52556282851b14a123764aa894911b947d63dd91f4a58345b43d1916ea573011c22f52b78c621f0c39d85baa56b19b435052b183d2497c103494787d61052412c825128d4abe1e887cca543170c3e5529b886610fa93ec5a70b721382935c1e90405494e190876c8f9b1eec3e647378f861cda8bbc4330c7211e421f47378e6e16ea89fc30d0c7600ec10251258c7211f434c50bd84b602ac07e44c18942170426040db831a17d40eb40d781ae006406d50af83720fdc07781cea15b0fac97450ab8ec61d7431850a987ae1b343e850a587a2170c2ed90a18bf640de20c8fe591ee23e445b44c784b60b7c16c44c3898616542634fe38b92) (q (ReplayFast.packedGroup 6 0x239c48989450b1e1a642fc860b102a42642ba910f0f121f84216880c902b438c79b8557046e213486b835100f61994a0990fb280e20dc45689130d32159c47393e9221a4d9c884937b1f3a07ac41a88ef10f20894155860d105e252c4298831129a20540178141002a05ec9a0809d03823fcc038812301f90d462b3807b0f521ebc887910d0aea1cd484c835120964d249ff90fb0c7200cc9b791090ca21f4c3b6484d846e155c2b3940b1e6d0d4639a807b005e501c1a88141106220dc19f894d115a4bfc45f884d1226442c33087db21f6401c88486350e3a1a5a803c65727221f4c2a0931b061205723edc4330c724d4a213c033011508de2ab856721c63cdc03d90f10f6a109c02b805d00b6016486b90991fe607cc33f85750582443c11b833f0336401c4568837011a0424006930b1f39109ea0481a121e201ec3da8557084e119463e44278aae01ec87887b51e6e42649ba910f13ae19ec2b685712812438c7298e5126a24a5c33086652216435c16182370f321c4c35c86b706c616ec21387db100d4a5e03d9413252e43ea9a8c07b1e6e42642ab8567121224444a588ef10a621c441a88c527824d42a04d0f11e6e01ec3da85570ace412ca038837106a22b44778879036a15d4887808f200e4f0686b93bb867e4f7a2abc557278206949e085571e6e0d5c86b805d27823cdc9dd910f209601d403d86632832501ca09883721f622b4489869926ce18cc31b9109221a11cc23686270c4a1f4c37384450ed54dee3e9937aa7774f042ab93bb0aae4f041ad94191e6e01ec33d80752586075488690d70c6e199402e869927ea501a9e0d0990aae502486b94191e6e016c9e0807b0cca20dc41a88ad11de244c43c8699269a18dc887941722195026a048556a833155c79b807b0f521ebc887910d28324264a0ac35b2829506603d87a9221e1ebc886889d21ae0174a0b94070116412c01993ff21f5505e03d889d21ae20d44778879267a0cfca0ac67b2585227633e83592585155e44e81a10aad504e01993452249155e79b93f921ae017403d866521e21ed48259407106a23bc43c808f221e19ec2ab540d8e6e16ec0a7853ea6f70a5498a489d9e6e43c403d87b521c6426402d93f921ae19949bd8341118a4dc408488712212252c417889d01160e349a38411052a0bba9bac56b281922860a585ba8aaf20d447788a1106e22b4489807b0d324d9c31986372212443439a87d30f424dd43b645538aae154a94bc05100f61a649b386330c6e442488687350ab24d5c23086d90ed50d9603981f306ca4a5aa06c7ab068a5034803c663200d50462a68441886611029d3c1eb044d23160f58665118910fe21f81c101c64e9a9b5c7f10f394da60858088a60701cc0f98365260510fe08490e31e6e01ec00f9369087e4daa9bac33f26e9503e3289390a00f244c4a29006a81701ec24481f324d20d5c19f940b21325036456883710b64d42a05c945122601ec19f8359221e198c3d4900686a3016ca03835127ad0d5e0f98356a81301ec0f9926906b2443c3d4856b1935501e017808aa8070174a0181f321ad50160f9835924d1500e02e805b21ae42641abc35724d150060388472a7ff1cd49d1c65727454e6633e9398a7fb1ac43f88710a7f71acc2dd53f980ee4a0a9fbc6510d621f4c373530f906e4c3c34b53f5a61e20da9e1c57127854ece03892c0924301d42ba847091ff1c2430d8921129a23fa998c06326614ea62e8855ea71b01ac237538988ea11ba3d3c23f00ba19ac3d393b2a70f11d403b846e923f177c48f51078cda1a8a48bc94d122d2496321854d0eb120fe4a5883e80f701ec23a86a7220d2296998935490af21ec4568924802300440bc435592be22941d4435190ae248c419407ba20e01ec9c680711fe601ac79b8075213201dc86b867100ae438c9d790fb0d4e11941a8910f069215ac35084330c664e1c9c443519ca63944350862127521e84084810b06a20d547ce828127e710ac177538d80ee01ac79b807500ae4e329f8c67108d54e3686b90f1047e42641a093f10cd6443c9d790fb0066022c41a88ef10f24e329f8c23f068207ac1138871129620bc0458033275e43ea9f7c14127db152401e815ca7d704bc15353e98a9616329f3c7350f394f963158714a7c70f8419953a98c9a192c87d93a9221901ee883807b1e6e4f86338849508dd4f7e0f99268a767023c39891fd8f1a4ecc43d456583e647f22b0c5610b4215929eed35527b705042a4817f0b1a4f6642d88ad11cd4f5630f8714a78f0ef416953b785560ba29d3d30b1fe54e1e01e8549028211040bf88bd2703252c429407ba20e01ec9d35305809205ba93cc56b0f1901ee9db807a8c1f183c30388c58682089a427c04d278d023e0f5808e80ff22fc2a4894d11c2164203dc109270e01ec03f884f1f3a042c9ea90e31fe6435c0f5823f21e210ac33893af21f649e419f88c5221e19ac17682c922164f6435048c5847e43c40f59305118a23bc43c82ed05560b2411486692215250e35686d2909f4e1c03f807b0212250c86b823f21e2438c4279380a7b310cc3258649221a4424398935f23c31ab48f05381a1ae443c33593af21f610cc0f5842b24f20cfc17682ab045221cc4a688bf088215249c4527988660e6418481af0352412c84c81410a9249e2427d387275e) (ReplayFast.packedGroup 6 0x18e41548227206a0d248284c65a12e441482483490ad62292070d29d013201840f5848f08ea002463281a714ae427487990fd213610cc1a081ad209a050401e854921f2088430780e1249a110287cc87310ee205c99680df02f142763329103121248240d686652666231484b82a920693196030848f08ea319487c9117220a19949a882a92526068c8284c65891e11d40d3909d06da0d242b58c64a6c7172c2ae5325a2261c7c8888295264a0baa881c6990d3a18dc31c872122064404429c73510a54cce879866521de411c99988bb055219ec45e87af241243dc9d38735067e1e829aac5cd09bd4d4e27584730cee444a9a8c6390f6a089a9a4c16502a54d1e31b87b10d3144fe01c913ea68315ac88b533b8ad643b299cc3ab06e14cde01e935ea64b10149925333a1de411c879910b0551483e2a4920ea64b4c9416e532f8cde4f9a992c3bd06cd4c865398aa707062a3297fc30102a5257e4af90dea5f301a44a952e791b2230284ed09b212a425c84e90910c7201842ab469d8d3a181c34d460d83d60d044628241044e21cc3068816a5bb1564906529d80d611b2885d10b21f21ea4879493f8f5624fa94cc5f703ad4a5e25280b0802b4cb400a5233880a48ca949c34106864272934c4b52535493640888bca47349448e8522781521334689520fa3a218e401e890b24da11028e8c6390d2d44fe25a9176a21f194c22e510b8f5a1ed488b5109a482214a854c0f3267208927f1c721056213ac66a495fa1ca090486849538586253633c8fe6929749d400a44718cfe11c24a0c0e9102d24fe332933a9263017499b492d8f763f8a2abc6650aad248e1209370920f0f5c992478b8f461e2a482c1f32539240e3e291d08f4f0d0c3d3460f80c6183a15ec1e9057924063dd90a8898313e426048f983c64a4a47bc5d12471073e0dc81ce840f07a4103420183d20802102c1e9040910ee219843a887b10cc21e44438866110a477c375241d07360dc81cc839706e40e5422983d608a2110c1eb044108960f58224844707ac11147eb8f7a1faa3f6c7bd0fd91fa63de87e891db1eec92647cf8f761f3a3e8c7bb0fa11fbe3de87ee917711f494b48499176212240cc8f91031235647c88f6919b23e446a48ad91f22332410c8ad1041228e45688a2906f22b441b481d91de2072472c8ef11c921664778858919724b4465487d925a21f2422c92d10890ea64a983a89193254c464473392be1cca2cec95f0b39225e4af889691d7248c4a04259927e096246cc93f11b120ee4a6883a8bdb252c2f6481192962042399c9310e65186e483861a91d3241430d48a79206186a43fc9010c3517b647685ec8b3b23a42ce481991d616721d4c8a70751096643f8258802b206400a48119022005240ec81d002920864108014a1f71f4c3289362a1e319dc23550e383e24c8286bc7c325f1080e320820281b706ec06d50af8bd242ba84cc247227d3fce0f892e683ab01cc0ea4153837a054a3a0c7c30e81099e0fa8266846307cc118421783e2085a10ac1f1042908460f88210842707c410946bd8f8a1af2183c1f7060d083e0f8820e83af06ec0eb47df8f7e1f7a490c67b1241394e039937c906b01bc9e8478980ee4a02193c5d5244d01ee269845c801300240d3807a855311f43c442938aea5052113c66503d60c9c113407ba1320a4c004807b00be3fcc33f90e3046701a40f982c104650a4e41a800900f601a4149867f27110a8e15183af05513946247846e80f720d403d4913a6be495c2c848bf8e3a1a4a454c59d075222a447548a580c607ac9eb932f26651f6e23e87da90f719ec23742bb8ace11b203dc0092132435c031807b0cca43c4149824108ea229415d800885274264004807b21e21ed414990d703d619941208341266621ec45688e71226449434c90fb0c66123c95c85410b1a0aee2b3856b06de443a149c00900d619fc237807b21c607cc0049269067e426487887b50132123c87d929900f618e40f9867f001201ac11982c32216198415d92690f6a394c728836305261a4c45f890a852701ec38e910905264f4a94cd10f0ad64f7245fc94d117e4d5494bc03d0fb5486e035910d8cee11ba825c06b2531401e331832726993e7635886e6909f194c4274f3785da48541774945880a486a454c8f91151231612088c490e31294272485b869e0f22429c67526d5213696e8696906b06cc00448158d6218c23c4c03d224a49443ed455784821eac0478327a5ba1a62004c07b1e6e002412590f128060c9a21fc49d08dd0d469ec817e864f0d440048f3700f6092c878824321ae01dc11b910f0f520d5c84c856b0912438c0f9867f0cc649a419f8e511ca608d49eb93db10b643ec45688e7128a4fa42c6878d221a15043978657064e1f543b94351a09601ec79b800904964dca11ac1f3046a08cc1a782be846f07cc9cc40099e6e01ec2448f37109a435c02e82370f12412c9c7878920963cdc2ab8237109a435c1a8807b0cca438ca0990fb00121a649b38637221244349bd9347011620d44778879269a4ffc88740098f12412c03d8f370aae08dc42690d706a21994a0990fb00a207ac2b3890b121224444a6894b11de22fc4298871106a0894045808d055600240029347021210fc0bd47899e6e155c11b884d21ae0d4403d86650ace438ca038837115a)))) (q (q (ReplayFast.packedGroup 6 0xa349a853c19dfe3bec8bd8297852e0a3410987750c3a187c18d8235057e007c118826706a60f2214bc325052d4e6625a8c74a72300f41868204a71f018c1a093a6a6fb196410a537b85f610141b553758b3e15da9b9c61d08dd4dc61ef922ca6df0334271536b82d647da9a9c18702a54d4632782128023017c41f9381002203c2978c03f0c8e412c1869051918e208c102504b8a92110200ac01522f50a5e14b820e996b193403d460d905a3f9c10a89450425046632d8214802b18348a88069002a32d409c8119236e11f47ef91c8996b46fc00a84750c1a45442418477239246dc3398cb48233011c24c809a81ab196c10940158c1a454497c91cd00d206b484780151f920104095809b091e125424991b7239246fc33087210c7222ec936890b02321a4a00ac60d22a24f7c19f8069035a423c06a9033013e00d48258139092611c404d8567008e01140c991b72232433c21981e900be050400a817ea09718348a892f9239a06b484780d5206646fc275810d2096123c24a91b7239222ec25a872120a1183609a860ca49b0a34109460d8c1a4724433c06b27c1183697880d50c1a08f488c804500d6026c247924c8c1b199497880d5206601840d6908f10ce4464022935123461ed415491b70cb6084c1468fc9013e00d40d390cf028218329a8c0d5206606b484792f110ce4464022866500c207ac7f091cf0f5e152c31b82a90d3246dc485865b126a084c10a828d06123f243ac809f006a186440b81410356433a433c061007618ec4339099057a4d068d1826927e5219e33288672596482448582250d320aac3da82ed266710b48d15325808a083a978d333237e04e423a92f1239211f48db806b008e026a978d333237e04e423a80d5206601840f581ad211e4bc48db806b0ce2026c35180450082192c88c8fc9239e0c4c04f9325007a10cc0a0894b27dd4bc699991bf027201ac978533388ea120c8e4923980d64af206ad23901aa047c0328eff1df64ccc88c804526824724120915104660b0430e92810426085417d828b04fe0f242038102a683125406a811f00ca026c02291190366468c999c2470472472441a9150a52749d443540d5823e01940d6908f2526472497891b7007a035402291190c8e06cc8d1830d040a21ac93a93ef2649035608f8065013611d406a52f1808e126c04d5293a4724a4c0d6908f0f6a0aa48db8065023e011c973c48f0135035608f806501aa472424a809a81ab0354949c65f0cca08cc8a840d581aa4a4c97391bea527047c032933282331ed491c40d58082047c032809b01aa123c8db40d581aa44640328041023e026c23a9351268246fc97892930232454432f823281ab0194020811f013611d49a89341237e029414680d5042618742238233236e4a4c8a85351814a010408f935122320a340685351848e48e29a0c11f00ca0104999c4930135046601f863b0d2e242c93692cb253649ac255826902314c960d390cea5e3019439091cd22f60b249d052938cca4bc494991d0a5e3242c484926d241222ec84781b10346468c07490cea5cf3f2488d92938e4247348bd843125e149368db924d2066018433281b323461ed49a882a90682423c0d190cea49b090491cc1b323454426332824304492266418882f25964824102926b044a4e9c1e9830b04aa0fc41d48899069913a602e8243280d138e27185a309d131963f89108956f00f46324ab5956a2adc2bc8aae929b0b444a6511ba47244fa889c14102f1442e21881e6a20b1cc49af878d11d6230a87ac72121d1427617d8332a12b19f47f350438606435a81ac2630c613fe6928869c9fef242c3494fd78ab211827cfc6250dcd038607080692505029e35c80a704cd089e928869281c3089c0708fec903712ac40d4857a47e4ad2113d29d001203840d981a7035a1254868895f044e215c82190e4844f018423a848f044e4274872470b8cda4e6a070c0e10e1606cc7f787b50f661eb47fa8ff7200a3fe2385d29d092a038494e870b0011215e03590348e1706cc3858fd721b11c2e04990350366442c03081eb035a069c09a84752086426c879904d091e19ec3d9834121fa445484a873510a610c47cf87a10f3a444c99287e10cd20ac438588570451410e88580610f6a1ebc332904721ee123c33d873510a643bc999879d21ea22ec34687e10562410a881c4b322ed42468bb9051a5ce147a81ac4eb26a611cc3d4867b2069410e45e92d90e1540d633b911a9faf1ed486940e1a53a12540704fcd8a921632632c5490879206e2a0846082b318d4391869281c3038486c929d091e43540ac81ad2085056601e88bb0a92230c93a81a7212205040ac40e1a53a123c0708ff51fe2206c0d98fee903719941209125055224247e6920903463f5c074c063118903860d9929d091e038481a800908ea02640d39051035a43cc84d834100c207ac8268141007a152407485911036144421e8c65117a037c9c0817881d310cc03081eb11c2237c93688172702482422081790c0e03a4114481b8a9200f40a0881b087a43e62878ab8a12b00f404f84b518c9414694e80e1091e40d40d38241035a42548238141007a22ec2a4881a80ff01fc45d5035a1fa090487740e183660382632c4330282152440888bd0879089e11390fd222e426c9a0904d06924f6a113c66518ca) (ReplayFast.packedGroup 6 0x18742fc87710a82162aa12d42302663f2411a91cd002a3e0c237852d0cfe049c8a880a12065508e00191c9278300542448f829087000c8e491cd002a3e0c03b807122a2508481941338006472400a8f83091204ca14bc843040904ce8bd80151f0604cc02c903300ba454402b82c1274104ce00191c9052e446431d93c1239a198411a80151f06022c41893432596244415e86970d3209a4390917b237e04cc9f9941d8f6a468a999d1cd000647243308235002a3e0c88493a705560de499982eaa79b046c9e64297a78208d400a8f83283a40cc02c808b283a40cc14b917aa83b012c0f893c10006472411a80151f0602940388029027e046c96081c12846022c4179209270250742b3819502f6433aa11c0151f06016c02e90cf22a20654941541d80e200547c1810108e60aac33f941c852f00547c180590096000c8e491cd105e4d0c9048911052e4544a10c2b122114f0600a8f83006200cc88c91b70cb645ec14693c0a83f122ca0b541da212454214bd1cd0006472433082351dfe3bec1468213052e18cc32c91a30d321ec48e74003800645eaa0dc64d092e505aa0cc05125b9505e026807aa4ab49548db53e18c9a4f82a0ac11b263d504e2b38472a82320bc042540b8c9e50261948214a7330c3c9cc53d9802a02147c1483580ea4af22a2c64725350286334802d02160282001c235000615149ec883528071934a0953998c8a081241ad1bf1f9200547c191b709c611ec9cc4545802a3e0c2a28835236e193433893d2906b00547c180031f9200b441a823527964f6400a8f8300063f24016935f239e4f763259412a7b34f6488c93dd08ea00547c180031f9200b441a823502220224418926d280612348db54038c8e49a29ecc67127b14f7624891bea7b3193c35053d3892e1a8a99ac16b066d4a4e25186bc9fbf0bec1b542e9824e0ba241ac0151f06017402c9151106a40ca65ac0151f061516a0a847f0a89210e949815c80073f7c001401188fe46dc0268cb4800746fc11a91cd002a3e0c008884322a219cc41a903300b2043c275841f011a20c4417926d107e01dc8a382ab01e6000c30091cf26be21d69d691b6908708d48e680151f06017433493352066043c27582b1044a21d443c8843268603cc0018084a66b473433480151f0601748d18235023a029420f933500e212348db8033011624c441782ab241203f49c781d1219d4cd699a81d100da4b0299ac2192346433c1b684b18682317a20fc015090a3e0a008c42b237e4cd477f8efb00220a4420f91510ce64f4220fc0151f0646fc99a8011051a44640188269046a473402e8669011600547c1805d006220c441792cb241208049d38309067e0e62008c011083e4f049e984b122a14f0600a8f83005600c41099118883f4cd40088235239a00547c18eff1df61874327911900624f4420f9150a66b00547c1847b282a151632691b6802300547c180112812446401884b127b24542258c235239a00547c1841f80ba19a40519033023a0b9415593350449028e334805d021e0286158808925d20892008c3cb046a00547c18017005601340258049236e446484786470ce200448a8805d2816022a008c64703d210cc00a8f831df23bf441a9147105a394c81982ab067e433c02c810f0282022c418882f24da4b2c40b938100224a6c2208205014602840bf85e5038612c42a2830b115108d68e680151f063bfc77d841f002e00ac9e091c9282e4f747e4804d009601248db9119211e08ec122864722a245ec8d18673106a08d4819842505220164a0191bf021e021ca05c83124da412aa01c13305dd4ffe8db801508fe3e0a9eed17b278247240158017002a3e0c9ee915104764464029804f236e423c00a8f830ce24ffc088810b237e40cc248833ca7ff00547c1805d010e20c493692bf237e12d455b53dd802a3e0c41a914720660aac02c809f0216021c417883f28054f060158017002a3e0c124911900a6013c02591b7211e3f2431c80151f061204124911922f6092c8d1824322a23bfc77d93dd0cfe40cc11a805902160a2c1928087042220c432c926d2822473a20fd1cd002a3e0c77f8efb27823f2420f93ff2232505c8e48243049645448d1940b22f5505e9ff91190c9e505623a94138ce21a8a9ffc0151f0611d4124823b2392454403b92bc883f00547c1802d1dfe3bec20f903300b2042c0438831105e20ec41f93ff2392090c125824922a2468c8bd9119281701dc33f823528130a2c192820ea7ff00547c1810b013e01649ff91190476454403b91470556500e07984eb257e46fa9ffc671002a3e0c016864f042609a406084ab27c246dc25a91bf27d3124435153e1891a117220fc0151f0600b49ee91c9083e45ec8df88350222454411d805d047e446404391a30c9e20c410a926d0656473c9d7935f236d4f7603880151f06090c8a8917b058240e29edc21504260c9413f83c8883f00547c18eff1df645ec093883522a208ec11f91192346193c10a8213051609fc18d83c9058a107c17653c1802a3e0c77f8efb27824464124823b048a47248a8917b234619cc9ed829127a14f6e00a8f832782446411d915122f609248e4824523464f669e98425025e0bba9e9c6731dfe3bec9e8c07704694f0600a8f8327a6468c9e0915104864f429e9c0151f06092c9e8d17b2392)) (q (ReplayFast.packedGroup 6 0x448bd830b027646fa185c133234600547c1908f005e04148a8823f206601640088109010a20c4936917b227e04bc7e44271905e4e04904883103d64e3c1a081410c2a08844a0911280230044218917a840300547c1908f005e04148a88133234608fc8198059021e0214418883b04d20a347e4809f017900460088607211e00547c18133234604148a8823f005e40cc02c917b0616022c4988831055620ec96582eb04d20804138911890eb22bc20c4201861a0802185c0110c66000c23a93c1220e4722008d08f002a3e0c09991a3020a454411f802f2066016400891c906161224045430b820a454400891c922f6423c00a8f830266468c017903300b220c4417883b2596482484c910922320aac175826904e30a347e4809f021602f2008c271237e45ec84780151f0604cc8d1810522a208fc0179033002220bc90482ed05560c2a008c0151f0601649ec808b021611d40088fc8861704148a880151f0608fc819805904420d048678491106909c600a8f83090a04cc8d1810522a200547c1823f211e00bc8198059021e021441882712392000c336926d209621d2138c0151f06423c017810522a204cc8d1823f206601640878085105e4824884917b05560bb2099c0151f06423c08291512066016409991c922f61224274882f24124424155842d05da423c09991c922f604148a880151f061224274802f106249b43ed91b7196a10b409991c922f604bc7e4810522a240cc00a8f8300b21224274882f2412442415782ad005e20c493687db236e4d0c488866504863be477e86990f5e473c32b8271261e4462138c09f0cca20c4965837303d60af4102889904e20c2c0a08355102e22bc20a898c996b18cc31d863722324c3c8e745ed8cb617b2099c10522a200547c191cd223208ec017903300b204cc65a808a826732d4418926d002a3e0c01781330c66193477f51cd8006193c95a4effa09646da689c04f2815224e39c83069087196c029860c8e673f9c4a2882c820b04148bd46b98ae611ca25dc015011a3e0a212c65b00a6118211ac0a91a25041611a810485771ae4133423580060b0c33c93d500060b0c33c8fe7002e08c400a8f831dfe3bec09991c9049609248d1911906a60d3c9ed4133a56a000a082c003020a472403b9378820b000c33c9033020a4e1c00a8f8300b21a6c7e48133038f44640a1c031011504ce00a8f83051a012c109865b084e46da082c003058619e477f8efb020a44647f38231002e1c5c38a84090c3e1ae4109821505164bb2082c0030cf201dc9c48003058600547c186790c7600c441892cb040a0c2408291a32732473c03b883311c6000c23987150ace18ac30f87b50b1a15043b8410590624b2c00a8f8300620af41348003058619e477f8efb04620d4c1a7871505ce1ae421283c88007050c867917b0976071c8a8800320661ccc1ab91a28007041400191c9239a08d4a1182bb223218ec33084bb0d2e1c848df81331f9245ec34c80151f0600b4093884310624b2c15e87b5268104160a190cf239a08d400191c928460aec88c917b0976071c8a880730c76198434b8721237e00547c18059020a40ca25dd42302663f2411a80151f0624449a1941d002a3e0c11a81331f92508c25d41c7802a3e0c8e6823500ba508c0998fc9014240cc00191c90576446431d81c7237e049c01686610d32210c418882f2596482415e820504d24cca399c00323920aec88c863b284604cc7e491cd0cc208d400a8f830d364d0c48887b50d310ba616082e88d3700b402c9368857750949a189112846473400191c90cc208d444991b70cb6014c15d86970d3618dc3da87328577050c86780151f06473411a82bb22a20174a1181331f9202848199425105e48248bd8003239244241558721237e049c96242bba84a050c86780032392473403991d10e420aec8df51d1a84a4d0c4889423239a000c8e48661046a4742082c2c1024e041203ec12300f95096a1181331f9208d400a8f8310865076006808c9087508c00a8f8302663f2401682350115050ea1180151f0604cc7e4802d046a016c0459423239a000c8e48661046a4d0c4888843237e1c8434d941d0286446400191c9106249b40998fc9108646fc89f91b700a600547c191cd046a508c02d81c70c6e473c319868290874d0c488882f2412050c88c80151f06016ca1191cd00064724330823510860aec8e8c6970d36474431986370f6a46dc8e791a3261f014c34142bb912646dc24582ba912720c49369423002a3e0c0998fc9005a000c8e4863920964d7c84791cf0fcf013c198937c8577000c8e491cd2686244441988e32846198411a865b00a6117c15d86990f6a1ebc399d1a3239e1a0e195821485771504a11800323921a0c15d858c8bdb014c22f4143802a3e0c02d942302663f248e68003239208d431d81c7028646fa25dc02d2689071e016866102221c8498780888287000c8e4863b03d200547c1805b284604cc7e4802d239a198411a8ef91dfa022c418882f268649b49658911057a081434b869904d609c4184917b0f6a1ebc8e78143236e122ca1241438866412c94d8441095e12ec05b85430b0a15ec40881430632224c2ce873306aa47fc0e387e70dee17b2a12c0151f06508c0998fc9005a08d4045882f2412210c41988e308da11bca1285670c4e) (q (ReplayFast.packedGroup 6 0x11d40464e4f9c9e014c0238daa9c9f36ec0228e4ea7a7016c9eb49df87620f0c15285b9037a169c0df8e971bbe5184723827313be1394273802903e6398c3148623138e08f49e98e9293bf391c13981bd037e277c25b84bd1d1e3a2c01481f30c46398c22e84991b6608ec4e35461837a06fc0f88028a8bf0fb420b49df837a06fc4ef8028a8bb042492748438cfe01dc421545b865608422c1c5830b0a2a62a2cc6530ca2156aa2bc41728ab226c45941998f8a1adc2dd4195832a066401443318a66157216dc33105b5514e3af87650c613e0e12a80e71f0547ee24e867108e53e0e1fc870523f521261fa8f828b57212447d427d8b6216ac2bb427984fa0e7c13c44018802103c406543b8f7650ea86dcf3b2222090c86d42db8cb2085a16bc2db076e0b5aa1dc8190fa134563cc943a99d7345467d837d19d534561c183751a2951464748028a89f1b2ca13544d8d96512e27d9426a8931c1415b4415882a476e8ed87eca88f457465a90dea88b19f411854438b8623b2483c255120d510629d8152a49707ec1c2868d249610b4879543f80de4a02a1ec6fd287150ee0c9836aa8730fec2f587eea37f143c8df54378caa084a448c2b7112213caa1ac5c90fa122ae3de878105e622ac3f654338e7614fa952c0dd2549223e44782b6a8631954108488f90ca223aa17c3a7062d50b644482b6a857084432c86550fbd3e0e2ef8f8292031724480542989421312a13c3ef0df650962f391bea84717c43fd48e984564c6240ec81d11d14cce2f19332a83b0fbc3f653418bce4d02a0dc3d50ea61f3a061c0c90185502e12d82e1081a0b62a03c5e907f64d029ffc6fd0fdd030e0618028a7cb16ac27253db8d1a455a9ecc65308bd206640c8958a78348843e753b5a4221f424aec5b109c912fe25084be8e4b2574392538f84320d2a430c89b10c14e2632b845ca70f19e411853798a6e054a9b4c23b22454d0637d87eea6671dfc3f6530f853e4b7e32a8214a5bb1a3439652c5a3e61f2a92cc7d305414956495872aa48b086c1a5523786fe455a8e8c4a109e5473e0378028a39b1bf48df492d8a2624b28e4c0cd05490cb619686f0a37f49143f751b7a50e13ca8d1c3fb0fda47a40e7517b8cf611aa413c82709d9454638287eea2331fbc41384f2a2270ef415051078a66156a867c5c70e961f3a847c6cd179140ce91b87ce9f931e1c3f64f838f021fb277fc2f306a93bf633982309123224446b4ef98cf64e32456c8ad12b132d632c8210950b12a42dd494d8ca21db44a0c62b0dcd24c6027820e918b05c43bb836a9117193c108488180ea11b242dc84510c5206e202885b05b915662a4803d24b2110226dc0450425051e0368146897714c4454441f90da4d0c03ed41d01150046332805d22124e9c17983f1083d000e001801100fa0b248bd407d802201f48bd441f8752222c15b432f8c964ad2157c071221904ce01993cb26bd0416017940725be1f6a042c01901560cbc10a401580de2532008c0151f0604148a88011010a08ec099804f2231021600881af01090ab633287b52249021620f91a3055a00547c1903300b202148db8033055e02244179209106249b408291510976433c1a0860f04424a6c155917b05da04bc09d8fc9096a46fa25dc1a10021107e20891a3055a00547c1903300b202148db8033055e022441984d5105e4824418926d002204148a881df0342078c867836d0682183c542838d0b0a1102157d033002a3e0c08791bf0c0a00547c19033021e46fc0088109055a02148db8033020a454402c808b105e48240d781a12346433c46291c9092214b2156d3ff010b00440288133010909c631d80310cca0164418882f2596482415e820522124e9c17983d3055a0abc0e3c355110209ea099c011020a454400a8f83047608fc12191192346502c8e44085810a3f2481980151f0604cc8e4941b237e043c20f8270826704cc0428fc9002a3e0c8198059091209c4084810f22f646fc26980d7051a071a138c4bb026704148a880151f0640cc02c882f2412206c8e4866504e24e9c65a813323450e3e326838e84e34d0c488882f241202147e4801100a204148a880151f0640cc02c80031df619942449109274e1a6415581330f5e468c8e786570ab24e8c23086270c56136c26687130fee1cda042c01100a204148a89033002a3e0c40d91c90486199404292dd239e18dc24487af0d364fd434c4085820a454400a8f83103647243329033048611d434d882f241201649d38133010a468a100c62727c904ce082915100220d040d090ce810b06bc008c10522a200547c1903300b2423c0178133234608fc0088109010a20c4138926d219e08043038665239201d492a830b805e11fc8254201a06600547c18059020a4544847802f0266468c11f801102120214418926d22f60c2c8db813b237e11ec978904b156e446431984b504023f24025821286170c2c8e4881b8c9a000c1c7c66d27690c2e08291510266468c00a8f8320660164847802f047e0044084808522f620cc26a88312596426488c830b236e014c32d813b237e206c3da838f0612080410b481b802245ec0979033211e04cc8d1810522a200547c1823f002201640178109010a20bc90493a710624b2c84c9119061646dc1ba865b00a64b6c41d8fc9013e02fc40d815e8617) (ReplayFast.packedGroup 6 0x36ee02684d325f5344e1e183b1037e034c06b804b054125c69278e08907f107c30ac09502763b522d7c647037e49ac9c882691c4a0124068447b812a4afc76a4271825a010404d409588f602546f8804d04e2123c1c7c06b279e11ba138cdc7090a11ec04a8df1009a21a473b8dc70b5e20fc7048059021e185472c80311b2e06dc04480a304e23bc41c78ee290d306f40df81f300ee00a223dc6151cb23b1c323803f09ee169c2dc84df107e382404a8df1037e25c40848d131b8e11ec02c85af011221a4418826924da0364024830b1c49344e1e183b1037e010409582a101b116be30a85af1cb125c627b85a70b72137c763883f1c12185472c80951be220ec97d82690082371c087847b00b221a42d7c23b0492091473b8ee30b5e3aca434c647007e21a4935483f8c2a396404a8df109ee16e42d381bf03763a5c08e883b04d201c441f80fd1d8e137c15582c9058200fc32392fb1de239dc02086691b8e08ec02e8815902a49aa420c2c9020520fe04a8df1009a3a5c08e86151cb206f40df81bb00e203f401493cf05920b047788e77275a3b8c11e872113a520ee2dc85a7037e035c068804d09bd185604a8df1009606fc74b828d025e034204ac0951c123a5c03880951c1206fc0dd812301fd05ce160940e817f06f40df8dba812b13dc2dc85a7016613940de81bf021a02fc6e381731cee18542758ef10cee01ac41d846f083e3b1c24a84b51dc60254014813512e102560229473012920ee03580471bb6123c311845c8c2b3a5c05f8dc7021a04d450e4173817e371c08684f70b72169c05984e503e601a46ed841f1d8e4be425a8ef109d604d454d40bf816605cc05f80f380ee01f205fc173005a043404f84f70b72169c05984e5107e3acc30a8ef109d603cc41d88411a26092c7718de91d8e12d405f4de9891a4b42689c4f70b72169c05984e5037a06fc64184b51d8e01dc97248419cb2091457846158c2a05ca2d7ce530ce616bc2da80771bd120fe95581728c2b0b0c9c940f39082016427580f305564e4a0b9c02d00b2043404f84f70b72169c05984e51cee07ac41f8e3b1df608fca36823b1d663964689864f1c4a05cc0a090a9102e20c4420861501e613ac77850a9886651dc7634efb890a1a6c974809f021a016473b90a91de220fc71d802d0d3620c4417926d01e251ec99e8efb1dc551ee155833f06924d9400154778b4e16d4029865b084a49a634182150652157a77dc677275a1a84763863324d120fe73b802d00b251dc242869b106220bc9368efb24124e9c19f883e9df7181c332866b1dc63bec490848d24d23b1a41fc059037a06ec03a819f0aea000c047883ea1530ac433484eb215151de73b823f107f06a475946158cda1a8c110c475010d05ce15892b51de103c60f5883f2412089411080f10c2a05cc408547588f64e9494d5473847a3962a38c5eb039d51b673b82431dc551ae121933ca8cb18d41218696a81f06fc0dd806f020d4e4e03b9038a55716bc2da928d80ee19fc1ab8de988e608dc2bb4dd79bae37a4085810d1b7d37a66cd810f1bd1375e6cf8dd70222380a905c1bb03cd481673182431d25401e8f692049f9b06ec955494b9296057275fc07d1bbe01c46fe810b00d636ca24cc653008e1264a354e9f8d624e4a6edc1bd037e011c0144095812a28326ddc1f1008a00a26c9c1930369226694686e8902b482c1124471806200b46ed42db809e0b6a0d5c1ab0902121c75f41ab9b7e11e46dd41a58d624baa03ec41f1bbe519474981a51d0a06ac6d9802d0496122403e8831268649b496589110f6a11c4745863926be0ab489294751d3e398c32f86611d46194439a81f3102a3a6a238c1bd037e4b94a368e47005218ec0f986990cca398a0d5d4651d2606aca328e93034a3a1420f8471113206f40df80289133011c02280431d16391c70b824725e111c623e940f28f50696a328e93034a06f40df8029035707c40f98e471cc608f44bc41a5a8ca3a4c6ef841f0b5e16d40d28e63046e3a8c1ab8e310aee06ac23a8470835715ac3d481ab113206cc6d94899a8e206f40df82491c8e4b940278e8b1c2e0c2c92b8fcc835751c4a399474834b51c401583731b26377c0db8665200e51dc71881ab034a36cc70b848900ba01f408293431d16244402994751132391aa3dc47508fa120c7458e8f28f3194ca355007a00e122423e8db3281f011c7455007a8ee1994a388ddf07860ec42d385b5200e3a8ca3986990f5e3a7c32887350fa6503c3b6816d0656157414f84530dd951ce015890b122249b49a1947300fa36ca803c7a9200d51de11e82431c8e01146d954758cc61ea434c5473808e010c74588bb1c2d51c631c863b1d16014c723546f84120a7aa36c05300a2391c84c8e16a62f06f40df9316a8d7134422e5469848a022aa33c23f01154f3e0de81bf279d4fa6324867127d151969ce841ea8c7208c30d52bd868631524efc6710c921a7a20fc3c307620a944ef8e971bbe518c74580471b66107c23a84892579107e0238db300a6391c139802b0b5e16d420f8249048a08ec7498e851cc608dc7298ea30aee38c42b58b10883f107c10154639bbe3a5c4ef85b90b4e16d421c84bd09ce518c1398e47009e385c2ae854917194af695e8e92a8c7169c2dc843909ce377c74b84bd07620f0c1528b0aa8c3))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c15e8e46895f06fc25745c584d20362257c02b006600c47458e4709ba0a6c06c4471877e16d43e9874086b718e494d42f585ea01f403b84af077201c41e182d3002e021c03d835b0b5e11c473145af891651e2238ce9b08e201f402b8ebf096221e49a180890ab33a4c2408e8a896319a411282b11bf912be1dc807d00e20f0c03b82d300ae021c03d82f506b603cc74d8e8b1cc637f47498ddf09020282079c48b01e50d6e358830b8cee1c5217ac3b900fa01c41e1807705a601d4043807b1cc637f47498ddf1c623a3c016848701461a6c74d882f0d6219dc904934d1d461fc43894127a50a1f42079c4d125a1021e03d8087273a049c90282f5026203ca17ace930492391a093c1271b650ba6749824b1d0904c60258130810f01ec9ce808684d71f4c108c42d100d06de324937e8357064c2bb417380a60232043c07b024e06f40dd8087035607e432a808d051e013ca2d80170056014c108830902e606dc7278dc31b46373c31c847d209615243d788c324ea238c49c93ef124a369c3988dd306b64b1c0cf41b7836e09ac0d48e3684d7090c0d48e2c836f06dc7108eeb1d86190c13541b7848612247098e7d036e39aa0b9c17300f506de0db938484d70c2c0dbd27727dd06ae093841f02e74aac043c127010e05cc13584b082e736dc17a8dc2810f049c1c781f90caa0234147804f0096005c0158053042205cc17480871c9e36dc6d181b71b85021e2ac8059095e37b47618e2108fe042c0438837118e2adc25581ab0dd912be02c8489049638646f18ea71176042c9d241ab87620efc3e9833682e70e3c00b8953005605cc0d5438f871e370c6d782411b6d06ae0d585af095e3aac1258ed08b5f3adc1258ee6895f156427584ae8ab338141258dfe895f16e42d384e100b212bc6f68ec3096a2e2a257cdd70496378c75384b50c7251d20d5cdd7005636fc7278d9f1b36372c25a84eb1b861c840d59090883f12bc20f8dc28a871e641b8447b927624921c7c38f08f512c675782491c9509ae125826a895f12bc739823b1ca912be12182491c8511ee75782431ccd107e6d7823d1b550e3e125823f1ce50bd6123824b1b5509ae6e182451ca904c632a829b0425049e0d381ad024e04c424a838e825304a4048807c838701ac04d4131812e277a093c1b3024e011409881c31d5e395411c8e728387070c12382411c85070e725823d1ccd04c602280470262070c7198e19002e010403e80471d4e00ac3ed88bd270240e49ef928305820cfc2b38dff038b017c9eb41c3802e011403c82471c22393c0dbc6390f6a11f42ac8567250504c61d883bf066638847578e55061a3b0c71085a70b6a15742a48b40824f06cc0de81bf02623abc74980b71caa08e40938e72826306cc09881b71cc6090474241b7837a06fc0934131836606f40df80b70262091c11e81271ccd04c60de81bf1c960904721812783e601a401440b7808a023204ac1bd037e18b4014408d851e50da03dc0951daa01ec25881311d8e11ec72c803f00f611d404a8ed509223b8c12485af011616bc0468e2508f6396404a8ed500f61244771824902623b1c323803f03d210cc23a8d97037a06dc0dd883124da4b2c220929b040a0af42a085c50a860c241e9816f260a005c6f8841f04d602ec25780b7102e0bd40938e090c2a282c0e181a11c75070e0e181c511511a0e2c28adc824f049c92745af811a389404a8ed500ae017402c8e771c1221a49278049024e107a046c47b1cb2025476a807b09223b8c12481311d8e191c01f847520960414463805700b220dc704945d011911ee0988ec700f611d404a8ed508f6005c015804b008a013c20f8dc71c4a124477188bb0b5e231c41b84e9010e39dc02c9039058238222d7c47b008a371c00b804b1be20424085897088f7025476a807b08f61244771447b80f6025476a847b0963124c6e3447b82623b1c31c868103e201ec23a81bd037e00cc434802928da015c0828e25011620c49368441270a150485c8ef4852f19643414131812a3b54245807b826201ec6ed40f18c8a0c4c14b407b826220542588ec70262005c04a8ed501e211ec6e38031005a39646f8865b00f503c609885af09623b1c04a8ed501e204240858dbb1be103c66f484b11d8e03c49d7946c81e337a40988e7709623b1c02b80951daa20fc6dd8df1013e3a5c07894109d2f06ec51680ef14a137a603b81309bb701c4704483f812a3b5409d8e9689633a5c09884b10b5f01ac6e344b1826212c403b8e76896304c42d784b1102b01d471d45af812a3b5409d8dda896305c42d7821907720efc7598367047e12c22d7c47b08fe371a23dc06b026311ec771883f1d8e11f40988df10b5e493c7048de9102a371a6f4cde9107e3b1c2d385b500861574712854916f937a62d7924f037a06fc8868ef1005120fe0de81bf107e00a46f4910d1de338240f98e7707860ee477882dd056225fa6f4c5af249d20fe0988df10b5e11ec77180471b8e493c7048489102b042c50c45af907e04c604a8ed5026211ec77180951daa36ec76388150056010402580491b8e396471282490fb6025476a8dbb1d8e231c41185af1d663a5c6edc42b1f99205623d8ee3012a3b548868ef10cc236ec7638639037a06fc9e780d110d200a419e82691cee07c47048e5900c20ac401f823d1029) (ReplayFast.packedGroup 6 0x4bdaa2ec3b7054d362e3e087bf1b15516e9e48bc2a86f368c58943a785720e9ca1ac6f30eee3a4a8a8c5e722a150be06e8ee282bf0fb474d415ba5b6057c002815aa84347a40e648c59b5623140e6541b8b4216c42735411834e24940f3540f83ee42426cfc3ef1b3d4a96a1c92a528e14ffe25e9182a7cb167c9f253fda3be2e7a9f4c7c504be0f22763c5eb1d8d20a641481149b3f253c4ad88b99b3e22e29eac3d125054f46032809aa7931f1c40753ad8dfe2e7a9d2c3df07920ccc10492f6a447488c431539d82e24d629c8c413270b47bc0e643a7912e222410d837b074d4d861788354a69f0fdc0e7533d837a0bf490a51a381f6468a73bc20902ce0ce2456c901115a39da982d00b287e447294cc06f020149169229299193d49161c3837b1a490e9e92283a705654c0e3a18e24a5e72bdc1c38bc0a5cb1d0c3e752c7888a0cc2466c8cd116d4afe05984e4a5571dac19b5267a4ce1b4a951cad91d362e7a94cc37d18cd3a8e2e88ea2a50747b443a5277867203542b05255a3de073a73bc5c90d9a39da926c6b1054148e61ef83bd063e0a7a482d303120a01bc49252138c3a4f528f9c679239f01cc7f351cd877a0ebc1e18ef4a34703e4014511b82c200a2889c2ff0e8111ee23d9336a2130cd419b804f0425438e28492dca1731f44854ce4b12b5424617e8028a097495445a50398bee06240eb4fd78bee3f5a81ac3df242a48bc17f86309faf06840eb4fcd8ba21114718855a911f42bc1fb888e9f9317245c84e8b8f2e3a2a414c829116d3e0e16a8ee705b1099e25184a504cd1cee3e084cf0b7619ec39d856d0f413bee026849c9deb48bc81a83c89de30bc41de834b04320b72775cd1b01ca3012660c3eb19813b9e037882c99830fa46604ee38352249276ac2ff07913b1e07181ce99a7338c0718c30982f188430e87a097e7305c66980e517e5305e07180e7182d3b0e12e81008edf1dbc6454eb7809a1182759c06512493abe24e806b08e53a9e034928084a3211443e811704a202cc0fc82a69d47111426f4e9b81ca17a40e74e9786360f22749c5f7081e1fea747c70f0c613a2e3c886309cfb1bcc3954e77817613f4a144e738176044a735c25f2525399e1f492209cb317940e74e5587da073a727c70d2525392e41584189c87101c1e44e3b8096493271bc1770bca0732719c6c70a2647cc7164e318b62137a716c6c728693896222816b0ac11976223865c9c4311142b047498e924ec270cc2a3054e096c1764e17911222ba042c1bf0109384e1fc91cc923f1ef448f42278912089a708c66528c9382602e94669c0b19fc9e8447988f2446a03fc47d00fd37fe1fc93fe8c8719843214d15881234526fec5e71f0537e62f591a2855b090415644e9891213a26f8c05d284137b601e904a84b307b412c4dab8bd636aa6d3c3f51b4d09c603582708a8b00fc2a24de98cb2516a6f1c5c72835377e23f93848d7319dc35c4ddb8c9e08526e9c3d1242522fe3d492f2902b195445f43238646205234dc6570d35035602980d49b9f014c8714dc787f647b48f38dc69b97501c43791d89b8f17ac6d581cd0eee05c42bb4dbb8b82143c2fd4db7a85e09d26d7c82b215936ae1fd87ec9b4f178c7e44da3879e104a6cfc5eb23da479c0e683450fd9366e1bd841a90b7073c42d81149297027c01a894a9b2f17843de85fb123e23c437991ed098e03740e74ab79fca17ea4efc18b080e0d9a4b8c2d505b202948e7496d87be444c19a493b87a2433a492c40f253122fe025829b042d22a626584d90b75213608d934e83a7074c2068102907f17a495181ca902b052444947db80ba4422113c639270a1ebc1134271892609c234dc0511fad190e31a88be8c2b126c91c45c5807e191c22045af9e3a40441218ffa89af3fb47fd823b1e3904160de81bf020912c635884718cee1c420dbc65126c104a62fc880a81b3213411240a1814236cc094847100f612c423a84d700fa4bec0db84dd01b1135e04984b188e2070a257c1a70aed11c600b804100f906de0df829b01a103667238e8b007e021c03d81bf01a6034425582690536391c323929b24be49aa050c1b700f60284242847f1d1e16bc74540a188e201c46fe83b9036e21a41e182d31cc6017406c8671010e01ec2578ddf0142135a257c471077206dc43483c300e20b4c731805d01b219c403d8087095e022c41792090962135e9ca8e9a88e306dc4348e6300ba0364043807b037a06fc03e8029095e4f240f88e8b1c8e191c23f808b106249b4965854524d612ac2e241b7802e01f40268e8b08fe036403d81b7002e01f401580d9010e01ec9f48e631d1e11c474d80a309ae37f2238c671002e01f400e86490d6211c22acc11b258111c631882f527fa11c217ac6e7019e1ba206cc07b05ea036423a884f0ab1036606c8e92820b07c4025802881b30bd406c8017009a01240438e8b1c2e135c6fe80590209135e08d81bb2581036617a864301b2135c43480870fb6022402c869a89af01ec0df810901a2185492f84d68d371a6c04447db80f620c493684d68d3706f40df805700ba00a46fc811b12d90366434864305ea021c0df80d925f609a4084869b057a21b49a1808900ba016408d8df88d3701ec0df80d90536391a321c2f5095e01ea26bc4ab09ae137474791771d151856043807b04d2)) (q (ReplayFast.packedGroup 6 0x360c6918df90f02346a6c1cd831b110ba61748d1b06fe360e6c191eb1ae936161ef820924b239da618c25b0ce630c47c14c0584b6490c6028c31185e23746c48d23a7b63612618c3df256a1c2c10582a0980b0ba446e8c3106fe3012174cd8906fe34a210fd33d04b60f7c08483c901423afc35f8d130542033c0f8820b1a463a9c10f82e89d4f490c95a838e9a47019403493cf105901960df825b05a601940144c9d8cf21c4a633c1db010a1ffc56c8b2d178a0fdc9778bbe843f19cc6334085843e02145b74c8b9ffa0d147ec4085884602122ecc3651d250216a338397010a3a9c2ec822b05be07cc40287c12179176604282df15ee3a9c12d8109100a1f042ec882d1f0601a475986c1256a0ba22ecc08507be0b7c40287c1267a076c75381f304b61c3c33e86731e3a131c4b884cf01ba48b42ec86bf185e322c0e783f316b5322e431892b177e2f048718b9e985f30bc6028c310d1a48da5efcbdf193a481c6454d1b980a348c68d8eeb23d53c76312861d07be5192753c397010a0b7c0ed8109010a490c12d82d31d4e20143e0870d0e1e096c16980652486042457b8eb3256a0e3c81a4eb3802e007c1ef820b05420a7c37180d29d4f201412d83df0f82493c960829f04161b0246ec3fb25451f2e17d8366810b0214407406780ce3aca042c39701091dbe14383c8810b0214a3340fd91ba1f2a042c08528f6076c07e421b9e3a3e14088900e81fb3a9c10d82fb0ede0dac57b867d1fce01bc07e8c678d420f7ca4140fd97e63c7407e900a85d30ba46d9476f85f63a9c1ef8073034206147f3833315ee19cc10492f7279e0f24118cdb51d12092c74a421b843208c4a229281287e19cc039821b18ce1dbc7ed9305068a405a10dcbf304353a9e753806905f651d2742cf1d1e1604347a84e638ed60cd210dcf1d260a03f61259010810b2cb410d947b03b6042417d8367034e0da41ef818f0342064c0c28333066e214c57b80851d1244748ad82b11d09021610581092912021407e8e63274903f611f8f1d05623d5a042c08501f95226732823f1b69086ea3d821b16593fee95a86a119a719bc3fd421b96b6076c0848cd315ee086c0818ffa99a71dbc0718cd3180a521e10d837f223952160ed8102a907082c3258334a903019404d801901f951fe345872aa8fb14fc2dd547b8862519aa3cc54b129550862f283fb1b4e05dca10547787ee4bbaa3acfe70cfa069c1b55467843e2dba85ec109128a4cf40df80a11d7e00a435f80cf1a253a1674290bd20154e961ef83c9274a059c97b50bd879201b485e546584120a8417a829ea547096c169924301ba1bcc9519470a8b719cc16a5437841625b29e4c06910594eb623a8698843f104410f52ef8dfa3b1c951d1e928711b0620686c0a533102c90a5039a5de1d627ebc3d10f9d3bc63cc87fa8daf0f3c589421f843e1b563f0880c8c131b5c30486d49b170e7c2094cc182d60ce240ec70f099d1b06387870d20690be628482f8874f01b403281b485f33a6c0729222849f040c805421fa792362c10f824f17862f141c982fb07c204240f38275880a06ec0c589df07920b2c492424f843e4f246c5824f28b509462f291f0849f042440681e708120e4c17d83e1021206ec0c589df079224940559298843f4f246c5821f04ea203c1f083730212203420d88b5116624ac412824f177e2f045898af703ce1a341b985f7173e142496e872b0d7e1b2c3798b91099e17543bb87df0e861eda127c373083622d4457889723da20340848bc116b60fa40f38bbf15ee1a34206933d04b624ac42283e106e604240dd85f7242a2e7c178831b049e142429592dd0e56002435f86f304a2133c11d8777069509d69e48d8b043e09d4922880f101a1034084920b083622c445a8883108a2efc5e083a70d82079c2ea83e1081a48bc57b82f90d1a0f248ab8263103a1f7c36f9108903b514c197866f1d251b0608482ee874f2c4c08480d71722144c36580bb1f7209e408981e70fa607e406e8fd706710be61f0840d077a0bfc17c8f830e1a18c4a2986df0fbd0be6206870f05aa0bde33e8e928567103431891a30e1e0b7213ad3c91b16087c406840d267a203c0848bc116b60fa41be841b241622bc45a88b3242a47b444b882515ee24ac42289a5177e0424346824f1722144c39586f303ce103474987771de21edc8d187431ced093e12d83df064e0c8481c92a2843f4f246c5824f1982203410f8373286e22bc5ad8b2d15ee330408481e71112086c0d4892501ba0e9a10fc80f07c2203408482eb19822efc4d189a717822d6c5968b1306fa0f3c12a94371d063a1c74288af1162079c4448355110617dc20782f105ee0be415983c9223a4eb410f821d03f209d413b80b501721b04362881ca85f1d9c7104905881e17dc159d387120a3a4a127cbc50212519c176837307be3304407841b115e22d4444884510fa2efc5e08b5b165a2bdc10d868d049e09340fc947503ce0acc5c88513285e044a159c6e505420a8c12980cf05660374a3254758166042c14f82530565519e0848bc116b60df4a335039881e269437282a70166031c0678029207203745cf850902254eb62078253077a0ccc7eb80dd275a0adaa33cb2d16b62efc176946715ed51ce153946d8fa60ce2a33c21b0d1a447477e9156a8cb103c81c89250306) (q (ReplayFast.packedGroup 6 0x43647b08239048a346a7b0d12f04763d8286cd0f321b208fc79c550183a206d2a7fc3bd075e0cea4b6c3df0416192c150896d077a06bc19d5123a9fe4474891824b1e7d53fea7f8f5304823d32a7fc243047e455aa7ec1b3067153ee17e816102a553e6036806f0f954246917909107912a5646a85fa8b07160c5578589152953de313861d0ed5398e0f881f71cc542a61e890a91fad398e31786231cc5488649d83d1244153d62f083ed29e717ec42e81cea00f0e1c1bd8c089803401c0e74bd797ae303c1bf8c00a5573d0495548299052106aa78c57f0b1231ea952d1e723da096c1708405254953be010801702dd480e1f79203266550c606a94310eea138a825d04b0835063e0c7822b06d90d7e1e4834f05a50afe1af82bea9db192492354eb87a247c2974c7db25d213a280dc6590ed9085e32a8216a00340ac800901aa9d30f348f8500186864002a2bc3e928ad527600c949ca9cf06cc10f54e58032005c07f4d4787020e146a35055a0aa41bc11e9046a9c7196431854e1860e0f22834c30f061a41a2a6fc73d060d0d361f9834ca9bb06e456c4947a422251aa6dc3cd23bd536611e8f6e9d8f0fe476354d7a50e52caa6ac5f526b1534e1e683189ba71b246e954d1879a1062a67c3d10fa1533629d8153078216ea95bc67b256d34a61f983fb1a51532e12a83d30751532642f88950631531e4a88e2ca8ab0bcc1f4942528aa0d2aa62c3e30791515e1ba9456a94f174427394a709c9530e32b8770a983195437354bf864e1b943f887951cd642aaa5ec0ad095152ee01280210201529e222852c9dff4c6c2af43f187e23bfaa52c65109cd343e3cc93588e7f1cfc29d830699eb0f8c3728d85064d1d5e3c0875699db343c67a94a719d9343e68794a72949343e6a383791a1d0c5e1798316a5471014921453d87de4a8a0a6c53d0e8105260a68149036952e6012801b01a552b68f691e7254906061e694ac82fb0604005817ca96f062c2ea81bb0bea14cc9ac879b0b7652d625190aaa9170bcc1ba948aa967128427e84f2a963010406954af86020daaa4ad495115d52b61f794ab8706105a455c781115552a63c188eea94f0dd41be8d06a94b0e0c69254a1a3da479ca32943901ba5282423c8470835528e1d78d82a9431bcc16e538f83162492455c3f506f20bcc0dc85eb1b5637e4455896101ba094c44d938f05a53bc635f87430fbd1d3e39a879e8e8f1024778461b8e8e1d3c30d549f8ce218c20fcc74303f1527600b81009d4f101c7534da387d6368a9fed3fd17890aee16682baa2b345748ac88998ca2226215cc6550571526e91f8214a9330c041e4549784b648b4150804b1bb552568f69464a92709248ab42b9808a08520fcc1f9062d0ad615c83a3056951462289450a923192c35086270ed9523e32782a2a8af515c47752a587f64a9271bc3f31c6d523630e876c90c3060c183411980a604621a6c1770bca0d3443081cca917104c90f8316a913192c3b64d85854a0a84025937c8eb7009c00e80d28eaf3614457460b8eb6182c3ab54839f6e3d7c085901aa8cf0fbc9a04e8f8e1a3a3a8edd1db083501960329466a02f0cdc027833480cb01943ff9016a8f717ac1fd81cca02f2f140ed901715b151d61f087670ba61f7aa38c1ad289151961fd947082db114c0b6928aa8a3174427385b10ac5512644280450665151623a8544a87f189c3504065a8ce10c4032542587d2104a9edc64f0c960ce2032d467072e0192617c5e901ca142461753a58de6037416b53698c5618943d053058a664bbe222928aa5ab19f43d052a3a4061fba92cc1f503e60b5291bc5f30ff5456e8ac90df04e63ea26c1c2d905aa01bc9604bf384923d32442c3331e82084a13bc6550dd10196a338bc300ca0bec1ec880517821f0413b87430e960cdc0b58baa84ef360c1eb806505f62fcc1ff83d9177e1b244d280a10f9a0f244ab825304c2221413b81f90666059c0d0816128a1446637d85092849438e29985d1088a156a032c065178542f607285092446402a032c06516b62f046c18bbf0d922efc57b837f0d1a45648ab86490d4240d631286e8a02f2efc9038b9ea0170fcc74d4ed58f863b527fec2d905a619e44164e858ba24b5215dc0ab0575086e742821b0216043c7d54fd98a7616ea7c2c3cf083123162f583fb23da479c4624f418666196419b4e4385f6390a797c255111d39ce27e8e7284cf099c1e44d85a3ce36aa5f9d46703b62efc59680651626095456c8bf31b093c7e1f784189e3b17d40eb4eeb87f2039ca244eb389661512753c5f50336075a6c4c67b0f3d36165cf888f8dfe223a68bcd170115360e0328b129a47091c8914d1b9e823cbc1238f4699a716cc2d2855c9943044478f4c678cda334a10fc21f21ca4da47a9421f843e090c12490d09863179c88c4c2f87e6216a602c919121908be11782dc97bf063c474476f877a0c84150406580ca519a174c3df06361dba10fcf31047a3cfa032c39700c902162308425009a0a7a032c0850ffe076c0328bdf194101960428c6704b60b7c1ef83ff1b0a1efc99e821f128a028435f82a103e2082c032822b217901960328ea6843f0214633825b05be0f7c1ff8d8503b61ffc3df8109043e301417f8c3105d219e4416801f1d6606949b882a101a60c8419342e985be30bc26380dd05d2) (ReplayFast.packedGroup 6 0x3754aa18db108ea17b42a0865f02320c2406a93bd1b8a0f141d987c101e6505c09682a5122a246c48b8ebd241224e448586950d2209043ac8db90656374234ac00f274e1a543c089da89ab07c40218dbd0cb6550c6d881eb2af219dc6e685ad0b4a1f142db83c7256e375432f8119061211d402993bd1b8a120c6e080f3025a372448d89190d5a135443f87311ba20a5c6dc87ab04820d0c1c5494b9b9205cc6da412daaf219dc6e692d109560354134865b277a37141e283b301e6505c1528dc91d7a250a021c47d277a11d423f8dc500d64dcc9de847f1b8a11d40358045225e07c4aa182151cea010c23b8ed2808707ac1848433078a16dc090812d1c0e37bc05880610052010c09f8e230a92252a9dec1f10c9e527a3d8ce891d421ec434e93bd121556a63e287c10e3a1c4474e55a78066440aad2c6551d31550e3e287c32a85568e3da8ebaab43245c3a486ceab3f1c8474e4d898f861f046c4559d89063702accc7af224955f6abc95992af9566e3d78ecca72f18e42409396ab3318dc750557d9d22121cabe8696ab23199402e8e8d0c72342c75095910f5e1a62685c7c30f7e342aacbd2512ae1342e195901a99df1f141e283bb0f8219dc15782d30e3533ae6758d0b19de0de4699549f8f8a1f0ca4f559589564c26025828d023a4c22ac9c7c50b6e0f1c2d685a5256e3b3a9e5d3cb272d5636016802f1bb1507e73c800300ba122449f4557aaf2196c3e285b7078e16b42d281f1256e19dc2ab8f030e3a000a2abd5790cee507c7798e7b0c6a01742448556a83f196c21c871d0e42563476b92f5283e21e46f99343005a1224704559192224d0c213558f897a4a6a1c4d2f510ee13541a187bf0f820e242088806ab1b39c473680f31cf1562e02e855684ef1f143df8276ab131f14ac3c7c108e13af63e287bf0e3a372413bc28f04ed109e24084269c831e1c75e8e8106823902ac2c47d09063b02ac1c7a90f6a3af2ac0c7c50f8219dc38d557f9d3a1c84748557d8e4255ee33b8e9caaf31f143e181f10cb618c2abbc63d0a8e12cc21d55758c0a2012ab9c65723ed049e28786c7024d55c63328698aadf0ca43ba40d98cca0362ab6c6fd123d55ae28d80e31ec155a61f685e121413cbe0778f2ea5630f5c36481268d831f043604f618bc2170ca79486d880a3d82425c0e50a0e53d2351c66f0d45183e1be94248393191c9584157828200ec0ab884b03924824436860f04094fa61ef921527d21c52ab3c57122f555962a58c568887110c48e556389461392ab0c28d01a95566189906ca1ef00fc1034f65a1ee151c8774a958bbe2a54a0e4f5d9eba151c7b2555184723d12437c5e10bf621bc6d555338b62168c2ad4443a59e110aa5ac5d10ab54ac695884429227151c48951f78b9647da9fdd4590dce1f149fd5495a92a106a99ac2fb07264cd29dac3d10d924ed47c25235944e48d4a5a552b88360e1c50653298afe289a91ad5332aa216fc50f8a272a5614cc91a87770f022854aac8a0b03364ca2aacca25143a1becaac85930b2a209ca03555fa4ca13b291aca252abe48d450e555f92c6499451295590b26165450e86fb09d954ae513857f144150c6a1881fb001152d62df8a1f2a661efc4b4952b0b7a17e440681e7037617dc2c4857f1432288422285332656156c2dd87952969557606e84ee882b0fbc20a555b8a0a2872aacca1d0a0a2892901c3cd0706480a949c6d92525555e36f87630fbd55561fd9332aaa70f34a5551b781de46daaa8c7ff1455553e077888ea85f05aca174e4f84c6393a7e4c5c31f9145461fc9150829b0c140a646b980ea1ae292cc3c301421afc1d882a48023090c0084d9787f6365a4b8d25912e136de1e98db6a8770f44a1d51058f4a4412093c5c3024d55362269349005150de3259436aa970f5c3e755498d062b529a9c16126a5551e2e08aeea69f038c9a75545803e005c06850f3a1e617eaaa1c67f0c613ade26e8eb6a283092411d914084cb099435e554187c21f7a54aca9512c954fe2ef941c8f4f45547a8912122de1e9c8b6553d80ba24faa9dc5df07de4282a9ccfe5083554a60f89528aa6f087c74b8e951b6a090c732553587de247aa99c5c3145154c62e18b86aa5f0ef417d8f82aa5b006c17e816511094d2629b9348aa57170450d550785fe541a721c1bb1c8554a60fa82a0aa4f0f4478f55258caa1bbaa91c6bf01414d4e29d9352aa432de42c48b94aa3f2c8c2c48b30aa3b2bb42c48afaaa372f5420d55199ea208fc89054538c96193c19a4c2ba3de3e12610c3cf162d280e2e085bf17192806500857f0b0a3082500cc250af230aa3b7c3df0edd27fe500857f0b0a27fa500ca010af2280a6a2c3e128a61f7a0e5c5e124c6072a698cd310b123512a8bc0cb00514d2617e934898930fdc62444db8caa136a9a9c2fd26a554565b695138afe2dcaa88cadd2a1f15fc56b550d87da1062a85c36505ad54262e185c1172d541e3b090d6aa0b14e43c78576aa07170c2df8bb0a7ff4ffc8c8511b88121fea803c65308b13ade3298eb697af0ed41d5833a8087010c88d4bd597ae401c5f1837d17a94a162f09284a4ab0f3c1e88b18a25f01ac022809aa1e721740e650d387da49527b0ce8b0ff53a5e1928e969a373d8486c90d3047a092468d50d99ec2092c1208d1aa1a73ccc12190d29ec3)))) (q (q (ReplayFast.packedGroup 6 0x2444904934306b63b3432c95432b261a24736435b8c6a004cac7801300660d6c255824b117638242138059027237d49848e0c827307c432c87e7027112ee7548ebb11761f9c70d44b9800e04840f6871d0cc204dc154847b24da1ab425c8ddf1d5112e631a87bf049632943a185b30b4a156c4ea874888f7198438e8635002607c448586970d2638441258e692a8619643d78eba8553048431a80131b720aa448587b50d250aa66de81210c6a004c2d285b324da24d4ac78d9d051a38ec3ba8659061237443da85470c16156c15441ed826e1984090871d0c6a004c23d890b121249b490484b90c2607b425d8dbd1ba2563c99b8d9d0a9a369225dc61324da048431a8013097637c47368e7f2b1e4cdc6ee8e150a9b0a34ab744bb82421bcc93686d10c26198431a80130a9a1c4c0f5824300ba1f6c9d3833f09751c4e7368dfb2b1e01c49d08ddc8da318d400983c507760aac16e87db1cda563c0198ddd2b2a0d6a2a6c6351cfe153415587da8c271f0c3df92f48a9b3b34706958f00e24e846fa44bb8556198438e86ad1b1249b431a84bb0e6227549d844bb9d9e383cac78071274237da25cc0131b6a07b473282432b2111ee0908635002611ec34944ad9c22399223dcd0b0242004c3d487af1ba23c147088ebd1cfd0aa621d86cd197109de93687af1216190a0f6c5ad0b664a3209cd5431c2904869de89150f8a1f04238812104ee3b2477986610272372401981ed1d92004c0f7812d1ded07be9af92512b3107b613b81391b9200cc00987c50f8607c448d82431cf219fc9ef81d529c60cfc1ac8e3d1dee000c2b591048273124c09c912e824307c40f681212b4a550a090ce650486048409bc493026e44ba0f6ce8d03da18e400987c50b6e0f1c2d685a503e23a7474c86610caa1a6495b87a91d4907b6009890b24da3a640988de100720d6c2559584800f030400395b71dad001e23d8ec1277a3b4c31c801305523b743d780071db61dcc3214007800e3ab49de8ed305523b743d7847b1d8218e400987c50f8219dc65b87131d220a341618deb1ce2565cac74007a77a3b4c1548edd0f5e11ec1348ec11b2a004c3dc854d1ce24f7c03b833f06b23b840038edb12a63a42003c6630e6218e421986ad0e3a190c3c5890b12121f943f1891724da4ec449e86850da207b400381ef0f1a12b425c87c9097611022a6d3bd1da60aa476e87af08f63b042a693bd1da618e400986130ee7242c936958f2b65184eab88243036237022a6c54d277a3b4c3d780130f82387c99b926d1216190cadd454da77a3b4c33281eb0c7210cc00987c50b6e1f0c1e385ad0b4a07c495b89330c623b8470f86770e624cdc8f08eda85534ef47698ec10f8a16dc3e183c70b5a16943df81f10cb21f9caa192b70c62387c32f87731dc239c475682410f560aa223dcec1277a3b4c31c80c100260ecc3df83c103e211ec6f586131dae12f4ac7926d1216153476e86590fce56d46f48cb52a86322462194491ce21b247088dc0996f092c1208e911b824be473846138f8a1efca92454d8f5e3b0425e854d0e863b042d287bf0b66156c2a38d608a9b3b0425e8cb70d92359a23dd3bd1da63b0406080130262012c3ba8ed704260c2432c8edd0f5e184c1948e1f0a9a4cdc23d88c31272182c36386c9196d184e9de8ed30096084c32c81311dae0304adc8edd1d8216943df85b30ab6151c6428c470d9a326223dc639266e11ec93686131fed56ee91f8edaab733ab41258dc12b623a42adbc6ef1d21499e933958eab6756cc6f555b58cb2084c6f480451d5a092c6e055b3851a3a42ad8c12b01ad56be25a8de08a3f12dc086851e8ddf1f143df8655051e1bbaad6c431100d56ae77b81311be9563e01c958eab0b1f143df94c0aaeb12cc25a8dd99c4e04c46ec5409836238aa096c65902594bd632c87e70ee70cac669877293a34be4746474993a21d2464a4ebd8f861f0433e83590f3d328e3c293b0993b1efc3e0842f0c0a202a4edce750eee0eec1e08eb106d208fc1a18c68926f1f143e082c3193904860908dc89267013ca04491b9d6a092c6e449159dca09dc74a483d8862202a344c23f25e909c63df87c12ae904b63e187bf0fce334c3b5412184ee36d2060c5b70b4a138409884de808703cc968401388ea16dc2d28043002604b489780c1024202dc09c812b09ca4b44ac2412188ea004c096804500d644bc1e285b703e21a241388121016200a441e9353253920f61e283b3041e1a5610a865505491a2623a8043002604b406084831d21030689793bd1d8a4b4474a813901e5004e02193bd08ea1f142db83c70b5a16940f884891d8a196c08c92d12a864adc73a8eef071205cc0798ee5002618f40608eec87134ef474a40f38b6e16940b9956109c9004e24493bd00863b14abc86771dd216b40f885a50f8a16dc1e3865b256e3bbcaa18e750cbe035413484750bda4b4408c80f3282e3b946f786ad01823bb43d2801281830c241958eb1047e0e22009c02d03d6150425583090b661d0c39893a90eb20ca40098eb101060e22009c933126e47fc41e801301811a1e3d587a31d52342c76646858d5a1c7436946199dae05cc74844d584ee3a32096d3bd1b8a04b434486850d0e328a096d3bd1b8a567426a8619008636f4abc86771b9a16b40f885a50f8a16dc1e3865b256e) (ReplayFast.packedGroup 6 0x13dc060810f0222381c9848dee8257028c08f800709ee030400987c50f821c8c31a81371cda090c70881ef12120aac904812b096e379c71d93090c3a38046f8871b1d9504ae9de811f00f2001c27b80c1002604aa09bc00701461c8c08f84f70182004c25995a724da242c7088139049639a430981368273028c0038723096613dc0608c8681474ef408f800709ee030400987c50f8607c409c81591d923b9401984b51be6012c0518ef30cee18c432c8ef7034639e4332824300ba3a64984828d1c16083c087808910624d0c9368911266e4d1c71383291d69068e0ac80a31de601dc4a98e988147056476493bd1dca047c00381f10e4219840518e792a8619641138ef68147056400381391d9212d46f993bd1dca047c01984f70182004c12180a31c164c2474c41598272001c27b80c102621bbcad784d48273047c03c93bd000e13dc24e93bd023e001c27b80c1002631d409c86ef1dca090c9ad8e7882734ef408f81f11d2a3a6412186552a863992096c71f1285047e9de800709ee030408f8139025a37243778db4825b04b40ac87c52b0e3bca0acc00709ee03043e287c303e21954377957b0c6104b600384f7018204b476486ef1d1904b633080070e42004c31c812d0d26242c936913f11760564ad587e71bb105660098661000e1c8431c812d0d26242c93693370a8e10ec0d69574825b001c27b80c1025a1ebcac28ef68273047c00384f701823b943778e94823f001c00987c50f8607c408f813902b23b1477486770c6219647769577118649d40d381ad036638e47118eb106224fba0acc1591d9607c43e187c50cee18c432c8ecd002616942d9855b13a239b40d98ea90482248c71a81a31d520ecc1e08e1d1e820c44ab24159800e01ac27b80c10b4a16cc0f884b302b2550c32c855b03da254c0d88f0083db07c40ac95430cb23a840f881592a8619642d985a50ab6001c25984f7018206c62a387af1abd056600981591cf6069c0d98e3f12463ae20acc00709661c8c31a84f701821f143e181f10cee18c432c8159026f04dc73f4159800e13dc060866502b20904643415983e21f0c3e286770c621964003801302b245dc936890b0d26001c27b80c10b4a16cc2ad81b10a9235720acc013007a0564936890b0d2606c63d7940906b50566009843b0a8e38ac0d884ba8273047c00384f70182004c3e287c303e237146e68dbd0cee12cc31886591ba21ebc09c8159121649b4abb41399b8a19943318db11baa01dc4a98237046204ae24e8c74823f001c00986ad0e3e047c6e28dbd0c6a19842598db50256367423c913f117a2304936891911b2242c3678159027236840f68db105824e4a0f6cdbd086607ac12091ff1b721d143098dd082731c7c23d412b800e36f40098e3b0cb209dc6e84121834e054a08fc1390cc218d403580070e3e1ab427b80c1002607b430e865902420aa4766959b0c86242c484890d121e245c96c88d911c6047c0958e0104664c247368de703d612dc4a18269097211cc2b3858d0b1e5684283897289734edc384412b89d61c2415582b1272639b208fc71f0256047c6f38e0108f713ac28f42a98026001c27b80c103da196409081390cc20aa4485815903660d6a154c013000e09dc25986350e3e13dc060891724da250c89f82692b6237d213bc2772aed048638f85a50b663a3475084b3024107b609c8045000e1c7c37984f701820eec3e081f12a86084c0f6828d1d1a490c2598d69199a1c146ab41ed808a084c1348635000e004c0f881ed2b26379c34384b70c86301434241ed808a084c13485ad03e216943e285b7078e4adc3308635000e004c2598685123a245c967890b227e05643d48df682730114003871f0d5a004c762863f09663a5409c82131c7609a49338dee8273196477680071d8a12cc38f84f7018204de2d285b30243156c2a38d5c800f001c09c8121277a04dc6e2412182724ef4762812103da3ac411f8e75277a07c4aa186591dda01dc33f8eb10026377c2a387b31186238ca09858c83db3274003412183da04e49de8ec5000e048400982a90c263bb476285a50f7e1f042d9855b0a8e31e464c842d192a202c363852119090aa6019863f277a004c75882a91cea0174704813310623bb493686590fce563c6f68e3b1f210aa69de801303e24e4caa182c10cb2381c7768059026507b69de8e95027304e40f695891d9507b609c800703da1f143e0813708e237320f6c007193a07b20f7c24300ba03620f6c139000e048431a80130f8a1f0c2d285b303e207b4ac48eb908f618c432c855b0496004c75c80330f6a07c43e187c50c6a11ec31886591e02244c2fc85470f7e1f0415481ef193219943648e7b1016311c16f939288f719fc33d8e7b2b163c0a154c0130f8a1f0c0f882a90cb21f9c3188e290cbe483a154ceb91e02377c3da8ff883db04e4003812100261f143e181f103da197c318865905510d6e3d795a285531a0403c8231006656a43d841ed8d0201e411881210c6a004c0f6926d12161a5c9b395a90cf6149a0f6c7c50f8607c474e86771bbe18c432c8ea08273001c09086350d02004c38e8661026e07b41548e8d1b6a3a24118803308f61a5c93689112686089c45d8e0902723a82154c00703da04dc33081210e3a0aa423d926d0972048431a801303e212ec12586971212)) (q (ReplayFast.packedGroup 6 0xdc0e380d90f821e146404011a6b624f44918935006e071c06c800f0f82320433280070f721e0434c8909122248249a187db0e06095c76d8e5d1b3200c410282bd01120f4c008400f867e071c00387bf0f8239147388e7b1cca07a431d80310e420474330842d03de003c485890d259623646c482bd1d0209a410193b10d5a39e43768d51101612ac38085f90a39080e3e0877b0f0a354a0e3c0070486092472240d9a6b624f43df87c101b2084474e40d9806e24d449180070f7e1f040e3805d01b2084472441c7926a00dc491935b1ce2047402d81a91c5d04760038e4500621984390934503dd036633093a7241224243df87c103de1c841088e90806f06cc49a892326b624f400387b91b6a37046d88dcd1b5a364421686650e4218ec11e81ef12162424965920925b2250c6d080370166047406c800100c6081415e8da904d224846ea81c704460aac17541c787a6003c0f5821d068e0bcc0e38ca30e0d071e35786ad038d03660038dad047a19940f7890b259600dc08e80711212482431d80d9274e0aac19f8d89261637549a681d11b5100de0038dad0f8a16dc2d287bf1b3a00dc10182bd1b9209a442186e892870ac403080d8926b1a9c49a86a726b6001c72b8e7504762bb4491c6a7124524fea6588b0927b33bc3df87c1042124e6003863b0c6e397a491c9231da6121449ac1b31b89248e0d9891b8912567248ac0071cca392411d8db4883b141c20e4913a15a47bc76348bd8a364282435c403246d210e376865309c11f9e06295168fcb19540d247e3820a01f23e4cb130d962efa3d8cb9f178a47ac5df478d873a105a3c5d15123d242ba3bac3cd2ad11dce1c9937a8eb30e1c20d47558efe50723a4c25b05c20b62368c3fd0da11d161c892e08e37177c6ff47138a361c261fc956c8ddf0ffc16f92428da30e447ef4691886210bc8728f53048a455a321c95f0c8608e4691468784e645a2342c3f90e0a039c6184643a23a08f48ab461987ea247a309c123023601f2306c3ed1f09182e00383c507660b7c15045fd85be0e222c6c3d11c5915462e185508aaf531c4584555919623d22a8c3d12ad115361f584188a4b13e42fd451fa3da38da26ac23b001112ee003860c897313eca1444ada422517a24dc3e1066d121e3a5847888f70bcc1bc8783069911e61e893c0887f174c2ae443b8702106a219c2df24b50e261ff92cc86b70b44080432b80624e64322830f10d624e43aa43298be616ea0e4c03f03910b063638002855317841f990f284ef077c405427187ee55aa11bc0e528c908c60208efa844f1ac435a82d8811301640878487011107b602d81ec83df18ec34b41ed806251a20d8c7672669056e1eb86c90b861f420acc6510fa64c7208fc11f17c21a2c5f1412b8aba4e242af411f8d1e1a4461a40f3a2ce091c8aa40a389a2194422c85550aa21f4c9fd85fd0a49010e33d93568027014c00388691085001e003804304e2004c2a080a2802709c40218013277a3b4a009c2710086001cabc80130cee3b6a009c04304e23a440218271023e1f9c70f80f3000e0464184801302e63b5c321815b1215047e138804301e6001cabc80130cee3b6c08f86430c31047e0218271000e55e408c830901e63b7431b890b126a1d64398867b1dc103ce0218271000e55e408c811f1d5a0cac76e87af0f4a03ca08fc7ad0f6a03ce770866f1da5030624585ec814710940798e908087001cabc867b0182047c0039579002604ac02195831936118c63e4043800e047c06080a309ee55e40ac848f0085056633f81399cca0904744412b8ace04e2060c12b0146001c32d85a50b663f8406041398146001c247929c8257001c32d92b90145047e051812b000e04e424d811e827313dc00380430d4e3a52051c12b000e028c9de811f871205cc77240a3836213dc003811f03e2001c32d95431cca001cabc86772b3e04640f681f10cb6550c34080a302b216b42d287c50b6e0f1c95b81b1065604ac27b865f0026017409c808926862444abe41ed800e04ac4a541b1836236d400395790cfe06c41c481b1000e55e432d80130f8a16dc1e385ad0b4a07c495b86772b3e3a24732805d127e3a920d8c12b000e196c3e285b7078e16b42d281f102e6372475a93bd2a864adc772941f0496155a08fc0f3023e10920d1c5f91009056609581111d3204c46f041398d02001c32d8013005e04e409880031c4e24fc4998eb48273001c32d8013005a56344998138825704dc0958db5000e035435f83c5076604dc152800701aa123c89780cd25a104e66f78ddd1bee54f46f2412b82560e2409bc7bf0f8256b2095c0072af2046432d87bf0f8207c439195432b5a19dc34083c507761f0405182d5194e323462787051d39047e003865b00a616942d99268818324cc2af40a380f20f141e383bb2a6e08c2003c0a3277a047c03c800709ee12749ad40a381823a3400380a30026047c9de80c11d2a1c8cad3926d121612b2060c0a3277a047c03c800709ee030400981f102563b1473a80330c7e12cc0f5805d253622f44638837026e022411f8eb10c263bb40d18ee902b219a409c41a38f8a1f0c3e08677247e18c20acce071cea0f141dd8ee905ba0ac42758cca82733b1431f843309ee01c409c8ee90d5a47fc3988eef0cf610fa09cc2c92b0104de9de811f000e) (q (ReplayFast.packedGroup 6 0x1f04207922e868f261c4c189a5133e11ec48d42bd8c5a188c37441ef83de0d1c15e90b0868f0d241a3911c83df457c1a390be806f108c21783b308521efc31686230dd200dc4b9878503de276201bc62d0c461efc374862f291227343df80370f723a624e6c03713b90ece21483b30f7e07dc0f8839713970ccc0b58e6283df07bc4e9497383e607c474a8e49047a3992491c9231355257e3f7871f0bf51e160f981f10f0924e60f981f11f423c2c11d8f98885307d40fb84290792077c49c494ba1d6449c11d8f58928726cc3a689ae927b437c7a6823b223924e600e8023004e034403e493783ea07dc1ed95292a460f2249ac6e507c654a2491c9b30d9225ea490c3750835246e0ee8974921b03942f494ea91b34bbc237484392f602ec4c8479d8c5207cc31781f706ce0db4204879c8f7327bc36489e88d23265c07289748c33434c20d44ff89f6474218fc76726d50bd6338940083cb041454b85051525041628b851509fe2a92044c1e524b20ffc12d83d9077e0224082833283cb1ee41ff933d04b648544a288430166079417a91e50ede082c02589710de61b0418f80cd064e1a440ed8619179628ac5708b63217a2e9a30cc8d90c32170c91a8ba5240e2b7a30cc6191b2e2b2a46cc8d90b862f2246ccbcb123e0fd45ae46918d222e842838a248d23146caad431f83be096c3dc894510860ffc17a91e50096248217ac3ff07b20224421829b0672096c76a86510f720b6417a831f03b6156217ac0a505360ce432887d304b61ac417a83a721210b6616c81a505a50796421808903ca1a4414d946c8d230ffc0f288430f72251490a825b23ca1dbc025832703be24820f2c25b11b2210c3dc83ff267a0f6491781e512361a4406141e59086096c8f2804b07fe1ee44a283d903ca2484063890c92434bf40698ffc9237019451148d990860ffc12d83d90f72236406380cf121b1a4484848d98112210c14d83390ca20ffc3738227023623640f1806491b3078c51148438f7225141ff825b07b23b549179371053e1954421484d8dca2012421c21127be1bba41ec505039516ae08a85ab0bf51f9657d857f15e91f6e283851117150c7e263806f0ddd022612d87b907b20ffc044923924b20f22044c7b907fe096c1ec808923ca0c7c1e48105820a1a46038807705a502263dc86bf014225141ff825b01121874371884d05a620b40ef80d287131a441c4824717e50e26798824b21bd02261ff87b90d7e028412d83d91daa012499e89710d621b04975838902364bf437280888f73078c3df87c110091e1632189c681a7007c00b80d28ef705ac8fb470785f60e4c19b470387da4a0c9a7426384c64a4a380c5c107da1abe36683c68d3347bc857463b8c9649ca2d6c2370b4b217420e442d8f2a1e3c31844278bc24d3a1e3c3d121710eee12d83ba8783096c3a482e107770b4c91687e5053d0da68f690ae86b746dc8574299850e0a641e44347868a0d0489442bda17e0d0c84f4277812e024c014426b8c720174121842727ea55c212bc06f06b5051e0528049028d088e12d924307560a8210ec07108d9084635886770c61080e1e8950c83db013475b8461026f195c3ef40d988de189425440a380d63942047c0492829004684a836b2501003e9ad8011001e001c1e283c707660f0406c813703da246c1018211011e12246d68dd108fa36f432b94190146505c1998da51b923674153830d04e63102108c4891b71080e2448db0811f001c1e083b30e860cd406c83bb091236b4187808f12420d9c6d4834118a907be3648e9883db00440078aed01b3001c0f680d91c9907b60038247048239120abc82b02870dd4a1241398cca4cc209bc137008e1efc3e0806b0136078413b4137801e0eec1e08011026e069c1b381391b12050c23e8e8c82871f0464083bb07820d9c62f85ad0b6615dc7208c7a823b1bc498d855c81b3091c11e8e68811f37540038dad1b720eec1e08db106d208e495e40118d4e0042044c1e3100900de0038e891c920c3c75040318c921ba2008ce95000e395c0078eb10f8a1f0c1dd87c1078202246e282450062004473a805d006e3bbc1b48343011e272c637887325964e6477680d90c6219dc77489db0df6318206cc7bf18da001c72b80310c6619449358ee50d9231a201bc7c307761f041e089210cf60d9c3cf4011800e395c6e280311d6209143df87c103e6036471c803703da20c493692cb00224e647698eed2a86001c72b86570ca23b147598ee4806f371401b84851da503660f980071cae37140188eb1048a07a41d983c11242550c77786330f5a036423f8ec50cae194c49b83351dda3b94774830f27321cc44f686670d5a518a06cceef1d621eb40038e5707660f0406c8ec50cae0cd4776830f19f503660038e57048a4bc40d08e228113001c72b800f1d6206b40d38e231c720c349ad8e750472055a01bc7bf0f820046302883c801f327400387c1126a003c31d8635127239241358e5a801f00dc9ad893d124624d40e380d9001e017419f80070022022448893431b12050c73040898cca1efc3e08697100e10b4abf4011926a4d6c49e8923006e071c06c800f0f82004448595710f023202008c11d011224d49ad893d124600dc0e380d9001e19940f592cb00224ec208ed35b124624d401b81c7139902269ad8923126a) (ReplayFast.packedGroup 6 0xd841ae83c893af050402f881093a71f4c0db49cf86025102499c65b126503c60a080f0939700cc9e5413388fe04ca4e4c141068a05fa4e3cadf1bc62b52061c1bd01864962079c0f300110f06202825b05a608ac3df83e30782030c0de949887830f8c3df840504b649647e783c0938317cc4e047e5aa8e16fc3f28af28d0f1a1c7d547e588221f924c1c3cd130525fe1e6897e8533001c14c47558bbe1d524e2c1bb2531270e23b95769383064c687474587fa1d124dfc5cb220d06c61f081b0937b1754aab49bb8c8e43da4d9c64b26390f161db83c4935f07ccaa149a58dba39aa4cfc4932435266e0038dac932f001c72b4991800e39221afc40506bd261e3df94b693070dd4a2a497f87d2522a13ac7c104e925ee1da952e92db19244b64975879a515a174c00705d125ce32494369287001c74b491386e643621e2c3c523991f964488913115e47b44a187e492270fb457d8913064e1d9caa98ae6928714cc1f688910b2616f40e6817112861d8c228855a928717e4406889112862b948578af0928717cc4bc89370fe24d6249bc5f3099e098c216493586061d0248dc5c115de246c57a89351122164c49b83270ece2be45738af1240e039457f87ff29d22baa49bc9351122164c2de8ae315f20c7c57383d315e2481c0728aff23e21ffc57549358b7e2bca491c5070a36323248dc57f15f5244e571860d15d522462e18afc90870fac2c9859509e6224446b839f1c951e161f68c4886d30da4478475b87c61b948e446918f7e5312316c40d079111e62e494ce87670f3c4bd43358c52188c35040378e3250f2013c37505e6534a00ec33502121efc00e83e3004e48bc9058431126d009e21183e7004e00741f181f503e2244c2058407006e11e41d982a70d7e26ac4db897f0bbe384a1d9c91308160074084875b05da24d201bc33513e2009c502806513ce27dc1e68375082622bc8f3862c804f1ffc00e83e30766244a00ec109003a009c06880368c5b27f48a889e28a8706bc2ae4037806e262c01b810912360cd490586910f7e210c491922f07c21f643ea89430a8618b417786290c4607c4350839922b61e122a1c6290c4607cc0fb81f10a86277c4ff81af0366388417786a1043e53c44eb4943806e0cd43df81092416248c91783cb135626dc49cd1df132d248e48d840b081e26dc4bd89971bfa25fa48dc913006f10c401b4913866a4a4246cc8f50839210e19a89a48d231a44084879d88620bba348c691035a06cc3ce88d9108607cc0f88f991f4208e47d448d983e2271c4e789c901763e647c6830d1f511e760fb81f127c51a46421893912f118b63ce89f306ea27aa26ad4e70c850cd63fe81dd066900de0fa81f107ba0a7c01b433592ea26ac4db89970d2247aa163c42701c6488a09dc3ab03ea07c49f5812305c218b431482c70842236409a813b03c207cc0f88913066a26f44dd89c51386270437f8505228a13547b94335866a265a447c5c3078d0cd64bf85e907ce0eac0fb81f1215e03bc8f68619115e0dcc20c90ad073e0f3444789e914121f4c19a491393c227e44df89f513ee03bc37f8505204d2366210840f0f731afc4c589ab132e26dc01194270dca13ec4c8479d87060df44f246af9d260b244924487847a36c223cc51b13550d1e1ba82bd87a2399c3e740238f3a261c4d7837d13660fa401192211335008e1a389b3135e1e744c383d103e2008c0e0891b0c1e269445885c312a2274447687431982260a011c2bd0f3a261c4d7837d13660f44311862f12ea008c3b6898312860bcc4ed89a523ee055418c88951162183a011c2bd068e26bc3ce8987136607c40b583390e86121c4d28533136618a401186af0b9223644c842bd8f3a261c4d7837d068e18a431787a1133e1e0c23c81f103ee274c0b582bd066511e6311862f0eda260c4a191a4868f26cc4d7879d130e0f44314862f08f2267c3d087830c1e22bc45891ed23ce254471b8da712ea26dc1d982bd1306250c4e88346857b0f7c15e892300051abe1be89b307d20f4430787b9116247dc4a892e488f326cc3ce8479134a170c4e585c3135e261c0fb81f1090e1d0c3a5899b02d60cec1ef897b0a66261c1f493a90d5e2642243c3d11226274223cc9b30c52188c011862f08f2171c2e48973133626443b6816b0a66236223cc79d130e26bc1be89b307d2272c243874308f1121e3bd84871335272e3ce8987135e26cc1e8898311da244e4ad882b0c1d1e764d986230c5e26bc3ce899f032627644ba83ed13961db44c183831286276c4d2891308f225ce2e3899b035e47da489c9b3135e27644ba879d133e064c4e5898313b626940f981f71a2a4c644db897f122625ca4e5c1f303ee07c41c987cb0756272a4edc5c3095b0f441c184ad11d927663ce899f136607cc0fb89df03ba150c1b98393134a26dc4c185c307de250c23c479d935e1e744ba81dd0afe26923cec9b3135e1e741c98983128625e41b985e507da0f440f981f72722480ca2f8171136e22cc204882506e21ddc3db868d13551e762f2856713660f443ce817107da4a0c0e649d3930e267c4cd89b30c52188c31789af0ed61e841be87830e9646924e8c5c31fad0ece0dd83b2939b51949d294388a87101c0f981f70336150a4b9c1e112d11ee64cd9221136511ee0e780dd027910a62e190a88767)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e1b1873d25a916965dd85a503c632da666c0d32581332e4a68d84996f32dc2d24cb98e5650d43db4cb7944207745b683d1173a485c56b45a5901e10442d24ca791aa1072651cbb908360e1c57a48ff96860e0c5dc487fa9f23b0a3e8c843173916962d28b6d176a1f4451081db10fe328a3e8ca2103b625f447f85c315ae4a143e84ca581ca2e72651cbb713c22c4242ec41d10ba402a64ec5c30bf6498448045a596da076c5da8a211656170c5ce85a515ad21fe2f08ad68b4b1694213425984b221fa644c5e124c6109a4d6c4fd01ca26b24fdcad707da27ea642c5211f9930b64fd91e9177a48045ce4c2b8f863f3a4fdcad71d362e724ebc3ef07da30b2453c8eb114d27561ef82ed0549075e0eb89d69373075c68b461b83ae186a4dac1d728f120860eb88209023075c408487f83ae21fa453c1d7114d205e0eb8816936302ec2188fae935b488ca3249a18cf63aba421c6ff10850ade1f588f111f622244158d8b056d247e3148e9282470f5c09148ff8a0e26823e8c9ad17711f3e1ea81268d87141c342466793f61f3a31ec1d707ae0fec2e185fb123e23c447991ed23ce254411b8dab2a961f4439886670c7a1b0c47f49ad91da2d0a4d3c5e91add268628d8d7089ff17a437f80ef215e4a1c27f499d87de47746ff499987de0f3c8ee91509327141437d9534931f1414958498d87ee14140778f60931322bc4a784170f6627424c2d2610a4926061f68c2b215d083e3a193a8809f083c65a804e92bf257ca93497d85be0e5c04449778d1614048ea496b889247ea468c0dd01b51fbe33d87ee917b10b464e48278cae11623f7c47310a21d2603889248b3b10243c887fa886f14e488944358bd203bc30c43a58a6617dc2bb43a18f4a1f3a0ebc9d50742269a0cac5f5032a075a1d0c3a10b8626d42df899d0b82264c2de89b10b1215fc4c789a1258e50bc8718155130a1d0c1d2898d190a0e0c21a89c113125094013d21f004d10d61d2898d104e26b21d2c3a10b8626d44d6859303b61ffc4bb89b907f61fba1d0c999135a14142ee88d123b21bcc37d86ff11e223cc47d89b9130249ec4a8882b081a322406e83a1136a26c42c2857f133a26842e989c10ffe0c7c4c4898d130a0f3430743a1886e10d43dd815b0b3a25f41d283a10e92131c4b588bd1319234628288d089c354cc27044c18aaa13025fac92500e202b4317810091a347644688bf4993b0654a6a4bf5886a17742764947928e24023f7c43517ea1fbc4b19265133214142764c9b881e036a644c435190f177427748279372209c4cc4c85879a0f3c4c28c7512f9209e282882699031d0c19348a58692229263ec4a3066931ee2f7935898f3188c01484530ab931d63b3832698db01349064c5f8ad636aa413c5e7086a209a62ac46b08da187400b845c989f11744df4c498cf60cf2623c45b08b2005c9b94c438db610b2620c44d066130c60cd879929a927560ee89d4980b0b441b84a0985f60e4c68a49d593aa25da503c37d244127ee3a187d10d7e3f324eaca090ffa275200ec2e1003927564dc8c051412200c1fd84351332039461489fb140e3a6c8f688af0eb22752614c6fb0a1230c2602c1e112d5209ea3386fb104d2fd637d899897e70f44a2f4a09936a28241e881e117e625ac8f880e513312fce2f48998952f20ac1014a93813206d2504c1e31319281650280e701c63062502ccd501ca2fd2051c67b014527fe20683ad075e0dc43f882dc9087039c1f585070bba210c850841d073e50b447849f18c5e075a4e3c9c71591126e17d849a8d0b27c42ca868493fb1b6419a49f98b9e1f7a4fbcd7701ca2ae20fbc03f03ed27d61f783d10b86105c3d687b3206654fa4f9c5fb0bbe178461e8585185127c61fc85070e0a247a4f7c3eb214127b61e7953a93d7096c16e49e9876a48c24afc8b711aa22bc8f383ef0bbe170c4af888e936f103417092428e4b13eca3386fb0e4926ae282855093171b1c4f44987a682142491d4205862608121e0c7310f4a49e2102d0390409007600e83c0818700740614937803a24da0a3c01d028d09de00e8276885b00742164211803a08423f3c01d0fcd010e00e804290db00744364979803a527a49cc01d2a9921d600e8d448f730074a5f4699803a261a318c01d1d1d18be00e91a28c53007474542b3803a0aca0cac01d0329188e00e928e8b8b00749ab43b3803a42aa19ac01d0c6100a600e802883ef1714323905083e7018c9c141f180a60a5a00ec1f7003a07cc4bc81f1066a190a0fbc97903e207cc00e81b3066a087a078c54b007603c20fac3cd2a7504ee2f78472826b436c09a914b04763de209ac249047a3d2200ec431003a26aa097c6992159048e36483b28047141437f80ef108653d200ec023025e007409181350c52188c0f981f503ee07c44bc86a1083e346c0d4862f05ce04ec348462f8f8218a431181f303ea18bc0fb840d1dea0b741f087f106e20e621d9c5050b8647d2097c98b136e0074097893903ea07c41e583b30f720a9a210d0af2a9e47b41cf887482770074210813b05cd27a62e483c693cf17844f049e581ca17a430c40238046262a00ec01d0862262a00ec01d0045278e2e1841c93c3146c958496988161a4200ec01d12d1013e06a804f0ac1277e2ea87de93bb0824a07406980d2011432c84ba93b3) (ReplayFast.packedGroup 6 0x4e549f489492a8105960b292ee91af1fc446b47698ed232926f3c07526b1101e2038de70bf2079c1a385d10a6606ec2fa81990a6605ac995928b00864ea26f3c5f9080e079c29983470bf206ec2fa9307101e51d42e9880d0db616eca5e8c9a98170fbc1f48c0a92930c844a444078bf2101c0f34b1f864e1d943af8684880f101c1a385f9163e2034205825b03760f7c3e08c9b0c5a4cf407d80f90c5e277406782a70dca203a58fcc31163e16145d6884316512c7e5e388431661101e2fc81e71862280c203841c90ff2f342c28bb0880f17e4406834711f620ac20385f90a0e326c07d9307138a03e44ee840b267a18bc06e825b02ce203c47d882b11ea21141ef841b02260dcc0599472880f17e4983834707be106c1b98b1f1c86101c43f8ea6963f379c4218b1e9bcf2f1c1be8b5c963f2cc41be8b1e9bc32d546cd8af09bab175443a4da58e9642a2618cb9b0b0a2e8a46bc9a50859183e5e68589170d0d1e1a38a170bf2183c0f344ef8bba128427c84ee8c1f183c6d288d7068e289c6ea88fb105624840c08a15186228aa6ead23523b228926d2c3471439235e1a3883f944e161450f460f94260d1e1a38da511ae2da42ee8507159a03946ea860f0bf216542e08b67101a17cc3dc935902e220fa46bc5f9101a06ec1a38da51bc237543df85330bea174c2dd849f0bba141c46b932b16e249943dc88f51b762d9a6f0c34716d1183e2d6841d189a2ddc47883f30be649ec3078b4e9b4b0d1c614cb6b0b0a2dca46bcc9b11a3037464343479bca17e41a381e68d0b18c449b460f9bc21d1a1a3c5f9101a1a14299860f068e17742fa81bb0f82326c61880dd1a9a174c2dd849f26561ee427788d724ca20ac47a8921083a17045a946858d0a1cf62fc880c8d0b0d1c30786850e7a16fc20e88fb1056106c1c0838315f51f463cc836c8e7b0f8c5d78bad0706106c45a88b3116e24ac41288d50e7a10742de87d115e51a16a81841d11e625446d28de30b0a2f32307c3470bea06ec5a4860f16961efc6f38b410a66174c2dd849f1bd62d341f78685163a102c5a68b4711a230a26f5c5f5068e2d243078b4b1bce2d042e981bb0f7e14cc2dd849f193630c406e8b3706fa106c457927b190d379e2c28b488c1f0f444f1858511f62d0441585330c1e27d49958b370f322d321a3cba3167e0d1c5d285851736174c29983e307062e8420d88b511664cac49588250eee1f4457843478b8623b43a6895b068e20ac5aa81810b0a2e9c6188b9a9bcb146c2838ba09bc31bcc27a4db1833636c26eacb3916ea2dcc6ea8b689bbb47bcaa94dd9983630f43428bf69823306c2c48c109bab510c93089e29ba3170c5ba4dcd8b7e2daa662c0e3198937069608dbd819e328a6dcc577032244326dad01b054536c63cc8d609b5b31249954d4d8bf2203a4b4c25b12d1041628381050a3635326d4c5c12a41369e5a48589167536965d888ed175d368602592fc9a474b8c6914d9d8a223222691cd23155d36661f595529b2b0f445144d91837a3f626c5ccb70fbd328e65180c7005135a66b48d718a0a13e454e4d69954a143c54d4a3b8bc2177451d4d6784be0a92316c7c104b618b264ac3ed2aa50af61be82bc989b1784a794271989a2f7464c82711929334607180e519a1042e7e08f77021640aa6b0ce93055e24926afcf6f1ee61c747b84d5d860a51026abd16b140a403a6a9c6c112e1309635b94bc91ff23fc6124a83889e01520cec19d032e00a2540ccd901ca2fe253fc50f2ad129be5438585150522e61f788f1117223ea4c2ca7f150629bc54089851bc535462d093749a8b2a445608abf12762aca691cabd0ea629da51eca3d146e290449d8a429a2f28f42c28a409a1f061c13e4d0b8dc61b7419a4ca3994600a2558c5c30b7e2ac267dd2f7016127c620589f0833306644d24ca588a252d2651d2f7252d1d0629c8740982b064c3b944c19836130460a48cf8322233a616cd3d0b0a34e25fec3cd0bf63f94a554b5986021a42260c4c108392bd61e8953a93f7141c2888d3493af141c2888d5892eb4e1ca22886a91ff1d4c3a58bfc919f061c0144887a1f22a7a362c071005118660ed82788987169413c8a210ffe2edc5de81db15ae481c5ce4279976e2db451084c304f2275c5ce8c2d0df62ef213cc5a50ffa09e22aac0e50c3113ce1168ef4898b03942f482370df6535a261c1dd04f109ee2aa84c284f32ed413d880c83ff1b140ff827884f72edc26285a514422db44438b1104f60f3c2798ad70bc232948f844f38a362e742ee8bb9194622bc45a88b724f624ac46a91d90b0a16242ca8ba916fe50bc5a184f3119e2d62279c5f70316249406e80fb01f213cc31186f31c42098c3b1886c919f1cf44ba81712aba2492443ca2116da13142d2851b110e16fc66a8ba90dca0c9c5dc94750e8623fc20d8af5115e22d4459868d23da24ac41287b70e7a27ea443c25b07c61efc5ce884b083a2b5c47d882b08362ee447f837d1c862d62262c4c5176d09ee588827b171d1f4634692dd1de21eda262cb6d14421f4459543a3879e485a13dc3cf0a36170405d86cb074636ec2cd84c5119e20ac443827a87470f3c47988fb110620ac13dc27b07463e1213dc0bb0d9609ea677c6ff264533562e08b8e996f1b8436d83348e7b1ddc3d48e7d1d25055e47d83cd02ad)) (q (ReplayFast.packedGroup 6 0x30ac1dd839503260a84a4b804b023205bc98982990369130618e8061098225f40ed8ccd0d2353946ff44c180c20c7426384c105be10fc4be83ff04b60f6c2fc88050d22490418394b90775130618e806105be10fc4be81db04b60f6c3ff862d0982168c66688d3185a250418344c1863a1ffca84806105be10fc1ed862d0be610bc4be825b07fe1cfc0ed85f9098e089c29587db0fe208d405983050bae4d640b881870342224c2b08e0f08724c4c260900f01ca0aa468e476f845a384a384c5c10b59168e16f825b07b636822cfc7d70db62a1229dc2d106d910fe0508ebf06631afc68941f78ea2309a08fd36504022522030c061023e0c740fb832189260c82194ccf510090c8621784312726124489143058f820ca20fbc31d290a0c7408f80610bf214ac0ed886f0b461ffc0fb930502c605a42328ca283ef076c27b81f71c290a1e299843e80c337dc03042718c92523a0a9c59f26d904e61de815325ed018608f8061035a04e4283851b0fb635dc98285851ad504e603081a7035a047c0498097063a076c21885f90272328c29d935328820c141de8cf5100a17cc2bb8463092a1fc46858d568273018418e811f012e076c09c8423085e10c42fc827125f60a1c030831d0bf2047c09c8271034e076c21784310ffe17cc2318495091e03cc14d8d570fe21c549ac91e30c56187c3b582999c0e2eba138c093012e076c211842f08623afc13882878e2e2014231849501e6355c96f829905fe32da138c423085e10c41ed87ff1d7e118c24a80f304e2355c96f8299050e19544ee86e7094e02c2138d3951acd04e6030811f063a248c0ed81ad10de38542d187ff02724c140fbc58504e104e618e81db10de168c3e089231c2a01840d381ad023e024c04b8423085e10c423a83db066252c497d802504ba02a41e484950be61f04491856723c64c4c3cc909529be0c24190876f0b0a00244e981f7257644d483b90c3230604e48d345a392463362198c4310b0a069c0d68093012e076c21785f30ffe09c49ac8495091e1e3c98983310b461c249a98cfb04ed1c264a68db480c30c74217843100c237949c981328d5317cc3a34061863a10c4217811f124645540ed886f1c2a1ed48b3939300c20c7e23186a080c3192c3268060858f14e4454411f863a521408f41a38c421aa208fc11f0bf214b208fc2c7063a047c0ed8cc5085e54740d186a7020a1c5c0798d57008a1b9496f87d70fa6443c6d4831f262637620d1c1a3058f0c7408286a70ffe047c0ed8cc5085e37bc4488e1b0b12385208fc5f90a5a331410d80b3063a10bc353810522aa459c63f82c703b6047a163ccc5020a0c7421791550d4e459c63f87ff17b1047e16387091236047a5ecc1db18ee2be2163cc4b058e2f62437c91b15851c263848e1519121eac4378c5298ff092c7a84c77912238543458c4b18ee2f644c68c7e9c37312c6448bd89c2b31446448be29c271e6c1b64d679ace1c52708c5c30c1d383e0d093af0ac124d629c893499fb141c2888cfc939f4d6c77c836c832f065c4e74dd99bb2381c6448cda926b1e4c49a4da1886636841504bd381c62f4a706c61f0429382e012801b29760652099d51922a901868b69161201e44847a88061026538260048e091ebe08ec8964e09848a5542703ce070a8e15240d690829c0f46ac0d6854b20ed38067008e071c1208e47a185471e95382679e85471e69381e122823f21ba151c86a4e019eca380411d8f5c9c0344cc2a3912a9bff0b7c12d83db261e10ca6fdc2a1009612ea6fbc10303b60c726fac61d1f3d37ce2da873e9be311a46514defa25e03ca66cc70919122b92113c3ff04b60f6c2198c2d044e1b9a5e9c0e519b11c265f38bd30e122f82662c431063930b61528655053d306e6158d0a8d2b096c07f92c100321a5414f473f8b661cfc1e44bf181ce038c60d43d587aa2dd258fc48908fa3d9a4fdc74b16e50d1e0778c4c863b0c741a385f908031af4407431d863a285c200873c91b317d40c689f0880310042fc880f068e2c7c501831d13f61f04206933d07be17e40f3920b193637ac06e862f041238640598113108a2364616436986d2476235ec5d3063d101e2038cc51819101e07280e717e110061a385f903ce482c406880f1936101c2fc8400880f0c9c3b288d7080d10061a384010bf20d1c40681e71936482c407880d080e36b43c787950b421af465b825f10e937b61ef921c9bd717cc36d86e10d8210b42674cd38b4238c24eac16b260925266a8827d0aee364423284631946342c06784492835202e25393c2863b17e40f3894908160d1c12d83df031a4d4c2fa89f104120c74067920b1daa0a9c68586e513aa1e5440549d58816036c12d834707be06349a985f513e2082414f82c90bf23a4c405494992921cf24e2cd1b141925262fc8347063a079c64d920b080e1e3c3ca8d0b101e1fc44d28dd4880f103c3e0818d1ac22524407431d8bf2079c0c6834726a617d4203816b26b219ec4ea840b13e2036c00c8017067a09dc49c81b50ac2334c18e89c493ab101c39e85f9068e079c0c685f526b219ec200833d1935101e203883e8d7b06346d68d610b4216c43f88795196e1af443a440183ce4d4c9059307101e20342008c9b12921e3c3ca8cb7293a4bf4a4e846525ee27524a4c18d07be3a4c6a884650cee) (q (ReplayFast.packedGroup 6 0x13b2044cbc107da022400e8b4501ba0f341c18c00956f076456c8bbf09f60fb43e48b131f0a22d449592dd15ed2ac656c8bbf17862c4c1f68fc927692abe2168436873b2b641a6cbb517822d6c2f2837d02ee1e0c1a6839d09012a961c38c58951315ac3db4819976a2f042bd8baa8a6314c440c90ce8f1b082401446918bd60fb43c0837d1bf2507406e896112ce0b5c44d882b04321e341a544c7898e360c348493f87d60dd4179893f1b451d5e3ab8180950b0b849164a698c521fea532c605231d29761f186e10c961f7a528d1a708fe3dba51dc25b080a2d62518c67726b60b5a4fac671093927763a6838522b927363468e7c8c8b20ac5f942058c8a0812426c261005107e615081f90fbd13e627c884c866313e419840898f82251404482e1018603dc00e880e931f09844a343a187a20fbc4fa89891162479c4a883a12a7d261628389ec91a3234449249758a0a2e2a1c4c1fb14b5055e2ee8157071125ce2888c9c9293479c8f693df1399251e20292ec902303d407b8028817b00e440880bc92830f4456f491b8c1a2c0a453c3e3081a0b8412d933d114e169c05092590d7e03248f287df12e2082c3af8630914f1034170825b1bd64dc48f280c90416354a449c50f0d964b72044c3910111048e37f81229123364401448878d96423a426c50f174120f639888a7078120e6560890114c51f5e25084ec8d771aec2544747958e501c593473f974e42bc57046d181762c3235dc6bb07911b362e98c408d2b17741c4460b837a5332292c9d7110d0e262e0852483cb10bc1c44105820a07922ebc7db1ad1168e2ee898e8b070fb4605453b8096130a044c2df011101b603693cc871310c41c4448187da4e42195c2450655105e1e88b9687ab2dc42828b6887771b1ca6743478b822c9205ec83901790cc61fb834686532adc20b432187d63e1218ec3d1128d0a6e2e18af484e32a9453286fd155509ae172821a84cb2a6c3668a5c846b129c1324227a4aa0f5465941cb890209aa05fc7811429012e18e80bf05be096c2fc897d03960e540c9804b05360ca4030c5f30e8e1e6429d404b817e0c740e5839503261dbc16f897d03b60ffc12d83db0bf201842608c2b100a32dc21982a11b06012ca4d406180c2072c4e0883e839702fc18e85f90396089c4be82df04b60ca2113c1cb063a02fc4be81db05be096c03083db0bf210bc2958d69100a089c06e85a329ca333430587d3053e376c989422787fe0b7c1ed84c70bfa48fc92081a50776344c2c141cb863a02fc2fc81cb0536089c038924e844f0c740ed88d301ba018491a85f3017e25f41ff825b07b61cfc31694df0aee05c45128a0b107a28720e5c31d017e0b7c1ed81cb098218b20e5c31d017e25f43ff806103b628ec6b492350bf623cc4a88321046a17cc11380dd11a6072ca6f939c844f0c7405f897d0ffe17e4217806103b628ec6b492350bf623cc4a88321046a14ac2f982df098e089c3f894b926b2224c0b88e0f0552478c543423580c235a491a831d017e0ffc16f825b07b617e42eb827107e6313406e84c7044e08d433c8331014119e639f83048c172ae455f8a4123d62a9a2c1c3ff04b60f6c219860b29725382260c0a106624962211c13314210c865208a332886290a138cab1130a2a2212fca6901de2a9a09cca69215e2a9a08fca4714a2296c3c58a2c817f097c18e8061023e17cc3ff939308061f0429981db07b617e4885842f04e228343219123008a069c0d6806b02724d6404d80bf07921e3c24785610cb2494a15cd35304ed047e08f825f80c248d418e81db098228ac50581338f16287208fc31d03b6108c21785f9221601842f987ff04be28342c18133092a018418e85f903b6442c217825f0ffe28342c184230be604cc0498643017e025c0d383210f82040c34a86791946047c9a98a250572556c8b5467980c20c740ed87ff141a097c32187c1147648d42fc8d690bae17ec4788a6f23da1f5c0f787f1278645ac35994c0826704cc891867918ce111c3504679a246319c35089730c96193c4a58e0125c62aba099c5f9026509c62f986a718ce1a8432782710c92112c32582a10ac2438c12e93be84bf0f6c2f989750e8e1e6433c91cf1fce097c38a86d1002e38323ebcaa514ce42bc51f41338a5635a4099425f84be1c5234ac79903260db2260ca67146212f65328dcb14d910fe5f88cd701ca2fda0e4c4bd0391097e12f924c861f0ff461542998342069c02a88ce80df0c3caac40618bf20c7403082990536076c16f825b07b610fc377806f258210cc616884d11ae21aa21fc5f9063a018414c897d05be096c19480610bf20c7414c829b05a225f40ed83ff04b60f6c2f987f129ca37fc06388cf0aee16d439f839506d90a6e4be82df04b60ca42fe84c707fe0b7c1ed829b072a08ac68a8303060236f41dd429ba7be17f214cc31d00c225f40ed83ff05be096c1ed85f9087e13041ca819318561dbc14c85a3196e20143cc818f0d290a662608061063a17f411584c707b60b7c21f825b07fe30ac1dd839503261dbc2fc82990e22201491f86db1bf50a663ed85f90a56018418e84c707b60b7c21f825b07fe130461583bb072a25f43ff8ccb05320a6c38580f326262bea14cc7db0982270418e87ff00c20b7c21f83db0c5a0c044be825b199617e429584c707fe) (ReplayFast.packedGroup 6 0x20662ee850513dd1f2e3e584110afe161413c86bd1546297c4cc8ab28f972a9c5308999157d1b5e02583a188224ca413c431d863a14ec2bf8ba310862f1a18ec26507421f2c1f584111842275c3fb831d21421af436b47f78b822e521d0c26507421f2e3e587f38b0a1f9e5d6884317351f2e20886bd085315fc13c43a188220c7435e942f04f215f45c2431d98420b942a688b711aa10745d142e58b7e2eba132c31d04ca4ca429d426594520f4491a841107d61064214888f115e22c43a1927b12a2289c1d08da50afe09e40c687cb124a282448280dd143e05ac29993a90ac24ebc13280d509de0b9426a8a4e8f97351441c816b0a664ea4550431d87d60c7429d87c9085242943a185170a0e14442bf85791a9e35647128d6c8f9315fc5e647b9870e2bf218ec3eb0822495420c88b711aa1ee42e189e3174636945cd841107d6495420c88b711aa1ee44f18ba30afe09e4214874302d614cc2b093a901aa4ebc9c982e5198213541b98c45063a320a3dccbcd174a10742bf95092a0609e44ea8e108e4f141455446d78bb609e236ad36111891a162e88c788ce7090c7f5466f83be19ba0c2c185295d19be008880e8c53138c737845118f9126e24d8f3d222a090c86e45d9875a4ce22b1c01b002e067a275c2c30bb112fe1f283c88937126c11e82491e95126e8a6823b1ef910d621a849b0482092c7a4449ba29608fc7bc4437886e2c7c528443788ee120c2428f68886b46647b1824322611086028845c873b06bc77f854281871efc170801d128a03dc06140898cf61d3a008c1df0daa00440ef8b6e802307641ce80110111104e2f987b926b1004600883e3019a1b945428ad9248a2e7c21a8b2c873b07641ce43bb888a4dba1cec011178a2b645cf861307da2efc2108b2c8113104404443018602058c9bc439187220beca2986a126fe19bc3a2436b8eca55021a6c3b306d500460ef801116dd0c56299834d0be624dc342878f0eba0c521b5c5231f9900465df801116250d9e4fa83b2862f1ddc60a4011897e004436b93fc862b438c6dc4011802210440448315062e0c6618c86d90dbe1a14216875f086d0c662ea95411c9e37543b2870f126d0c5e36b83ed08220c646768413115e47b42f98b5b17822e7c5a285e9039a05c418b8bab0a664d643c78685069b1d8c652431787da104c45888950ea213ac18b431987da3e1445a892b1162225444188af23da1aa437987990baa2f045cf8a091382064c2f48b451756073c1c1875115ee1a340fd83bb04fa1cac6db86bf09ee4afa008c1c100220e72178c9bd0baa1efc386870f0fe218c41d9853521ae1fdc4ef8563077e22a2008c2f10822022436b831900220dcc1f6834d02e23e1445791ed06cd0d3624d83e1213a0bec7a084090f963f7c3cb87f10c524a4c1e18069036900461f083ed082622bc8f68011114e07340b887070ee61d941a64011915e47b41f68393002205c41b3c8a70399004617d83e1081222143e5801700210c6618c81f9882207e218cc8a707da1b5c209938507da0c5436b8413115e47b41b388b510fa0c645a28bc101ba05c457b868d03f6093410c89fe86cf39644d381ce86330fb436b84131166209445a892b115e47b4208808917822ed41f683191cb10d363f882630c510c662ea8b9f06322bda18acb2d1e5e2e7a178c34d07da3e1418a841101120bc445791ed07da229c0e781cd075e03740b883ad035e23a41b58818862b0bc41d683ed1f0a0fb418a85e5115e47b40e68171081206bc1b3436b82c6188c3f3929685e30fb47c2841101120fb445791ed114e07340b882f1081217540b5816107261f2c7ef867d0f221fc4465853f10ea1fcc251890286331a341dd8ef115110c5666e8f2f1add0bc620880890ce60bc40fcc1f9154a341a178c8af23da0fb436b81551162229c0e780dd039a05c40d7889508121c9c1b5818f05e20ef418087e7252e188c5a28319062a07ec64f875119251c9e2ea87970fe2232c13187df07662062339c41107da22bc8f686d71162229c0e68171035e225439387c9070610240aa808912e20dac1b682f106060c5418c81fb0e86277c36c86df066a19cc1738527193d25c620481550baa232c3ef874306320bc41b3d3f906cd232e36c86df0c51229e2f28bb48f93338c7978d748e4f32f47978d0087531b7c6ea4145912a0ea412981448def0ed416cc3bd05fe0b62366c0290c461b32275c1fb15ed12fe0ec8ad8811302245c843bb8d1a4b74275872681132dbc04483bb177e0fbc4c58bc287772dbc04484bf177e07643f08ad915ee0eec17086f716b61ec66cd8949115d1bde00e80dd0f61169e18f86a6897f2efc0ec8ad925e600dc59643bb8f92512c5cf420b87c6096c150922d081a1f0499e820b12e21c3c38686c10b4e21d20fccd470706327a0a2c3e303f103b620492e11fbe47cc3fd40bd82c2059c014408996de02240ec810929ba2b645df8bc313462ac45cf83ed1f921b1c1dd8269094213ec2f4943b129e255c8f688cb039a073c25c84bf028a03ac07680bc811302245b7461385c2096c20683e3003a046c07b8613245a30b46158cb70c6208b44db461b8df21bdc30d4089978a2e7c0ec8ad9177e13fc59685e909f612841f687bf17822adc0448b5b073a229c5a28921115e47b493d81cf15eb0374a058ac18de6)))) (q (q (ReplayFast.packedGroup 6 0x19c0f342cd8bf2019c16682d18ffe079a166c5f900ce0bec5ef92d70f82083405e8f41213a1c1c95382cd0ec203fc2188631081a1f043f184f305ad0b3650482fb17be1f0410680bd0e0e53dc2394275a7b61a849bf862705aa4aaa106c1bf131d060e5f38c6f14b6402c648406783b20b640c180670366076c2fc941101f22a9c05e83e104ea0f8407c806708160b44a2482ef281e0b5402287650671060e16c81db154e060c77182d9154e076c0c182ef081606ec07c80fb017a0c6c0c6831911b2035c1068e931ac24cac387870d059a14e419a89431505083646c86bd063203ec07c80bd153a1f043c78795041a01541de8dad08b2401c2d0836a877b1e542278906863703ec4d382d883072a7455189250306062449283e108160bbc1de87650ebe18c43b4420d881606ec192831b041a3bd2553c1db1a992a8e07c80fb017a540254ec2fb03160e4c5ef89252a0203e405e427585f609d254dcae906fa2baa530c16b24ed23669a988d894ab170c5e64a3fa24e3d64121917485b3076c39e42a58f82103499e83df05c2033415292590c590a961ef825b05c2033406286c3054a30b416c80288e4f146c393498993122b7a0b2c53702c91f963f28aea818b098407a84a5018a02c216cc0f705b128be5dd8e3716c1255643589072a0e25524cccadb1313168c5694907881a1fc43c7890690d71c3c3ca886a8753187430f83a892bb48ac9cb49558c6221aa153d3c5054d248e2d0895c920f0f147c148bd92aa248c52a43bd9ffa21341de9016909b21347fe42d5877a0bfc31882d48ed3542c7494713a8a63fea37ecafd15f22bc42d18ae285ef14cc0dd85d1060a128c45e42d185a20bdc773456590ae159416b46c385c2096c1ef946e888701d44d342bd8c7e1ab422186ce82db14cc0b6420f841e0af413286d7020a2b5c1fccbb716223cbc5ce41058dae04142e083f91b3a0cc410781df14390fe610781050dae09940ef804b07f21ffc5058ac5120e2b7a1fccac515c22b6c1fc86fc820b083c0ef810482472f2c3c58ba0820b048c36b81050d86542435e8a028d871b0c54e836915351b0e3ed8c88820b083c09185f9020a201410781230dae041402586bd163e1b0c2c2871314c11b0e3618ab91b1e35dc6fe8cba8d8726241b48aa6820b1b5c13281048d3f1614513430b945226245e441058be61ffc3e0804b072e17e408186c30a6617440b589d50abe1da4185928b020a14b431284a325761a7c7018eab1da2038c3da825e8d87540c361471393120da455146c393323794644430b8a661da4216830b10d5048e10786d704ca077c0918ad10bbe1f8402587130d7a275457286c3145d1c4e5598d170e262db2091cad115c21ffc0918ae50096041460885dd17b217ea091c7ff15be012c4ea8a3f156e048c60c4bd991e625444ebc9d715b528fe5ec8ac48d871b0c5f58105256228fa517cc3714861c4c61f46c3945e2fa43618bee82472b7c0918ad297d72b4c3618ae097b3048c5b6cc350b0a308a5accaf10eb22e8a077c0ef01c62aa258fc5bf17661e2c5cd4b1d814a00a2572c5c315bd2ade5f6858517d52ace2df8ad49563170c5dd4aad89f22e4a552caad115d29866b5878b1b0115462a88ba493af2b140ad8ade9313146c644420f841e2edc36b89d7041e2db40118b9c841f1b5c4eb8a61154a083c1fb8bc9178e0f444c48aada3da42bc5d0420f80460fdc5d28c310b861544854853302d6083c4744aa596e21b5c544cb75131a2da2530c9d714c22a24550cbc70b0a1af45d64a898dae008c537c6bd186129865b889d70dae1af44ffcdcd06d22da24ebc26515ae099436b89d7159a2b6c5698adf0bba14142e183d113dd275e13286bd2a911b5e0488b1c857b077c29d41cd87da40da048cb310122077c0e6857f0a75073613289d716021b5c56385e10f8e28444b98b250afe16944ea951e81232cc4597826513ae4a9c56385e10b8615fc2c4858514c20f7c59083ed07a24f540e681cf024e05c406e89ff02d64d2415e8393213a2a4c0da8209198e024465142bd964a2cac299816b13aa4ea465f8743057929862f085c316420fb41e893b5024e32c46558caf13aa32b252fc5bf1651293e11a833493af09945278ac714be275c674857f19c1297e673857f19bd275e595857f0afa15e46648cdb285e06c46678cc30b82143c4eb4a519fca1832527ca4f16651d1e8f387471669293e35e89ff8dae2cc24ebc177055126de5978505164d1006313948c84cb100413281db16710e8628d83a08803076420049a78fde4b24749440183b60994200951304f110062fc81db0802076c61449999452283c50e8123144925d6698857f0afa34ca4b8c5790afe2eba49bc04b2a2924163bf8b5e92070fe438d9333178d099e2db826684cb076413248bd88a6114445e46fd8bbe1bf436591be91d313e44ba48c58afe162441c942f16fd229e5d68505173520e62bf858517511f2e8ec8ba4863b2e742bc8b9a84bb097494b426584ca2c7418e826514210c76132831d1662104421486bd0daf1614594431d84ca2cc45998b2713c623ec415875915c909961328a1304ca0c721d0c5071a050c7659f8843168d0ade2e18b4a84cb0c7413286d70f9620e491a858507421af45048c9b155a29bc55180dd0dfe47641be82b6907348d45538c211572) (ReplayFast.packedGroup 6 0x428447d83e910562cdc20d837300c10fde0338a13143a289451391d9070654e21f0c1d903b615e413c41f583ea07645878bb3143e0fdc0ed8b6b07de3e1445788b724f623541f084db943e102c06d8b9b01ba141c20e8595190d0fde0fa83f7089f076c5b543f783ea2ea45d980671682480c5d743e1965237f45cd41f583b630a40ec81db00ce16fc1f083f7141e2c6c586850703e90fde03381d90b7e076c1f083f7089e28746f289ec889f16fc4c2869e87ef28ac5d3841d11f620ac21d8afe87c32ce45818b4d072e27b21d0c37507062d7a1cbc3a1142509d64748aac83634d0456941838f0e2412039c78b16d1019e039830900ce083c13280798afe2b72039c30900ce083c2bf807900e602441cb81b103062dca0d8c57f1a9626046bc4183825e09d203cc1df00e60c24033820f012215fc52a83f7144e060c5d140738612019c0488073041e06c403c857f072e544c19084f3115d0e5e1848067089e083a03cc39700e61d9c53040738612019c4b8820e80cf01cc03c8067158a136c56e86bd2a1d09863468ac281ef2f342bf8bba80e701e4039816b0dfa1c041f680f703620e4c1168f85115e47b48eb8171152609845588a550b0254c2130c07901ee0e4c039816b0e020fb437e81b1045a3e1445791ed23ae05c454988b112a20984307422d962e15fc58840f78e020fb437e80f7045a3e1445788b123da254451785830b864ed471b8bb6845b1c0437e822c81ef1bf403c807303be05ac2fc87bf0ba60f843b3947501ee20321b1c5150a0a2dea116cb17160a2c441be822c81ef10342b0855f01aa194c2d485b50a6a53fc19d86310ff64da41b186eb13d2031447b80f7281d1c0637e807303be545237ec07902d61af437e83ed0e0e1c4c2e193b5178e16245c18701260a2e4a389c3ed1f0a22dc46a87132a124c1470847138f962f22383d25507b22c643838b150bc214cc09391d9040622c44a889d10e864ea45c54707952e23ea37ec07900e6077c35e8dd10a6605ac5838b750dfa256446a81df1ba217841ea85fa8dfb552c480815b0e864ea469b45a38a362f1a2c1cb6102b62d7218cc5d70afe1fdc2fd407985fa019c03c9548862f1d64561407986320c5c03c4565975a2ecc44f8b9a862f0fb42b18bb3175e3e1445791e70eaa21246d58ba9062e2d5a2b1c585178e2f3c44f8c308a3f481c5cd45179b962da218dcdcb14390c662f0831b00f20fb428b8bad175e3e1445b88d51b762e3418c88c48a2f0f3c2df8585074e2f1c18c8a7f172901e628b807916d5145e0ef807280f3145c08480788a2f30a42c281df144d0dae96e8aea8637019c1b58ac50a2e0dac18d8a0f162a077c58389ab1619145e1b58b1889b7266456f43bd97a2372c5d243918b4628721b5cc3110fe168c5e3858517590c6e084839085a32eb44f08bb08553160c20c407380e60aa4168816b28ea1d9c26d94fc85a320fc03cc07305521efc1f082d106d60e9c18d807305521efc1f082d106d60e9c03c858514de2a846178b56874f20e44b88bb886370b941d38a6e85fb2c3c2c28b1685ab177456942d185f60e4c17e42a985a228a416a816b05520b441de85a5142e0e5c93b874300ce0c6c50585e1246a552c4ac88d50bf6289c2c4816b143228749828d70877b0b44994431b85a2283a16ac83f05a30e440b5831b077a178416a839705a249dc3a1851f0b4a145c307856313aa54222b1cba510ba2d8228bc5c312e6552c4ac88d5083a17ec28b8b7b13aa2e2a28fc57f14aa2f34aa5894f09e7147c5af43bd86360e440b58067254e0e5c93b874315ca2b7caa58959194e2b4a18dc31b05aa0b441de444f8afe2c5a1dec3bd07b3170c58c43bd961a060c1f98b0487230dac16a82d12a060e442c28ba3074f060c1f98b5e872330c40c183f316ad0b461cb83d905a201ca1b5c0672a910986130954a8637019c56242fd833e512216cc9fb16d50b4617d9470859b17e413c857f15690aa620882d484eb15fc5d142618e8649da116c5db02ee12042bf8c2080e701cc1cb82d48307141c0728c4c82c305dc24040738bf2019c03981e704ea1efc96b819f0342060c0b08431045a4f7c89186a708c61a8431087650c921e7c6a89540845b01cc0b58971098501ce2fc806703ce06d403385f925ae09d40c1822d086201cc0c8816105b210c49ed8565256a0982116c3ff0f7e0bec5ef8707213a0e447a0875f0862448c3f184f2830709d43df85f900ce4b5c0b0822d02d6067c16882fd117a27cc47891ed23ce060c6d58afb0f021614631422d84ea05840da8067045a0b3435e817105a20bf445e89f3055223c463791ed28f50bf6437923485a32f742c28be2859b17e403392d70f3a01ca116c1b50bf20bec5ef819303ce11cc116867b0e8909d62fc8161100909861ff94e501fe2214109826112f6516c0f240738ac622141da82fd00e5067e17d8bdf041a02f20b0c0670bf20b4416a843100ce0b540cf816b0dfa06840b38161059a17e496b840d04ea17cc43593df22461a9c9a887131ff612449d7846512f6503c3248e09109a1fc405685d7011e3544273427592e216920cfc1b505aa0b342fc806725ae103437e843104ea54b4039886b0322255441693db224501ce2b1819f110a0e9c03993c684eb0b3437e85f900ce4b5c206827505b34f7c89142d58bf2)) (q (ReplayFast.packedGroup 6 0x22c445a892b112a220c45783cf07da06e413a8b8b2ad2227c2cb8b990e022e3c4e085f3172a094c5a940a784d605bc03380a7045a0f6458181a523b22c32116c60d116225440ad8ba50c1a22c44a8815b116e235406291d90f922ac4143860e814f05bc053806716062c34a6d8b1b062a08b2053c06702de09ac1f6860d115e479c05388b711aa22d4495927b0bc209b41378315173a2ee48ec85050b1216545bf8099088a148c4fa849d0d0213b439686f30d7e098c1a6426f8c1a22bc8f380c504de0a1c15d9407174616245bd42bb979e16245c44287a60a1194311426f977a501c5ce426d8c1a22dc46a80670afe15f45d18b8523b2141429194310fc9029e0538315169215fc5a1426b82de01541358adb00aa019c5648ac5158e0c8445791e70e362b8456e857f15ae270407c8acb0b2e166449f426b80aa2b6c135805501570734055426b82de015413583ef07d22b8456589c12a2109ae02a806715920f3420c88af1162479c4a889d703622b8412bc3152a2107362e08ad0815703e405541a5879a07320c6c055159906268f691e718be51ea0b7c16f185104065838101167105861ba816082df0bf40b7818914a206340d28bad0c1a22c445788b512562254441927b07da17840dc8b9b114e476401185950b2e297c17283a70be6094c5ab8ac10d51094e1c183cd05e60d5412982570de61ca4395826f04da1ebc6db4257881a133c16e87770432260a0d2ca510b0a16fc61891d9178d06362b18564831726745d3418980ce2d1c5a08b030b7e0f3cab48505167d05be02a80ab156603e602a8adb15a603e48ec4101a8622baa07dc40906e103e602a88fb1056106c1c18adc8157019c56440a7967e2d1c9a08b4c811305bc0de88a080c32ddc5b48b71280e2b3202ac1db00aa022420787c103b201840dd8067014e326c0c689c10a66382ca4e83a500e22fd4a6f8101060a02ac2e984be814f0764053861881b715ac85a40a780aa029c0ec85d701ae17e429582eb1f5615fc051d01d144d01566a680a703b202242fb87c100c206ec2e9805501f2113412b80db01ba062c31781d11d2614dc2dd849f014654041b985d701f606242fd85dd16d228745c586d1108d06262e08b8b16ce2344466841a81f723c447d927b1056234420d8b6881f301840c480f90a6636b207cc06100aa07640c480fb01f2188c0d2804727a106960ec86190bb60624053950106e60c6447d882b083625d20c5c5f70f8206ec61285bb0a6e14d431784570c61062605381d90bae17e429580d70112019c64d9411124a18640c581a907ee520c2be8cea80ab076405385f9011214ac03085d300aa062407c80fb0c460a1c2ae81a523f5062664d81891249015603081d90112029c2fc852b0bae174c06b806704d603e407d8623050e15842ae86190ec61d7429b86310c5e3a4c0ac86a300aa0114177800922d61a1c227405580c21584a808de900a909ae04480db9936110c49240a783b601840ec808900ce17e405380db1935029e0538d4c84af058c0d089f0814f02243f780a6834b14dc13b40a78bf2019c03081d901123a4c20787c1037609ac1008443124a3584a5d949d0576111498f80a7075a0c1c4de81a5060249740d784a504ae0db20d2c7d3034a38840d7836c814f029c1e494b50fb2506a053c7d50fa6029a135c06104d60222180d41b2515099e0c58860814f0f2413380a7294d06260c481a723f509ae74985f704d60bc60d0816902c627c214dc5d10b761294342426b8e1e1c3417883b3075a158486b84510c6102260ed806109e6076413c85f5031a4d64180826b01120f843ed95090eee177c03385fb152a23cc4a88b73160e0a6ca2186fc8113018427981d904f20c0404483e183b20c042eb854c8603076c03081d909e617e413c83011011036e06d83010a6636b4038810121c612940528899294d036e299840b01b636b403880f907c10c0629985f5031a4d6433d81bb0f7e3a1425183b321c652d46d688a91e3a0eac4ef426b83b6076434c84f304f201842d48583011317d40c693590a6606ec3df85d32786022475383011b5a01c405686cc811317d40c69359037614cc2e987bf278619ec06b80890f3e157c2ad86210c5605a40b1845d014612a44f8848b015a09aa34cc1db00c2076427985d100ce09e42fa818d0a664d643828ea7060236b4038844525de438c342808f0d324c7425294a48e0b018427981d904f217d40c693590a6617442d481bb0112362487193a9296a4f0c6d68ef902d2058c9e284c9043627c4175429b99fa0a6c6788cf3115a33e214dc9ed0536170467f47018afe2e5237ecb7513da2f422d4c1d91455160e58d8ba7173222b45e8454d945628945078a1d142e513c50d44f383b6019c26d84f3168e2f1c9018b7089e7019ca8984f31606480c58b44f3913e2cfc9018ba289b715fc5e7444f8afe32ea1fbc57f0afa2a621f0c62325dd07d613887050df6299a030c3e1089e01841f081d9143e1f9c594406187c2113c0ec81f507c20e9c0338c9b031a2d04030841b115e22dc93d88d509b50f860ed8c2907c209940ec869f0b7e0fdc20e8b270fe62e8a1fbc3cd11f620ac20d854d07062cc21f0c1d903ea16fc1f08c9b031a0fdc2798061083622dc46a841d186101861b98061074113ce0338b03167e0e5c1e785dd083a) (q (ReplayFast.packedGroup 6 0x30c5e485c3168e013c06286d7025e2e82062c0cd07a20f7c170825b054a2a1492c829f17961afc00394cf128e367c5ae40c3968e013c0948b9301861b5c0628ba08187013c170820501862f2c4a488f104a504a61ef80cd0dca2a145e3857f022d04160488237020a143c09486d709fe1542094c5e11b7623cc4a8858d11e249ec2e0850f29ea037402783bd281609ac5d24105846e02440828b4b13562cfa082c237012204a436b810500460fb42a88b8b174a13dc1b185c3111e42a435f87431f9a0c72094c3ed0bc2013c09482a52a12105c13a90a084af2e944af8ba6846f02442f082371b7623ec41582570dae13fc5ac42578122178411b8dbb11e249ec8f385c10a1e53d406e804f003a095c59b8b4910922d34a058b3f04d71bcc3eb4257809e170428794f501ba007410285e11b7623ec41585c104ae372c6f0425795fe366c5b14237809e08dc59e82570dae09760118b8a84af013c170820501862e645a987b115dd08de1f180cd0dca2a1436b8023167e31d4618409183b22b6c5648237022e024408285db07d6095c5728adf07a2049c85489ef15a21d0c28a8a011c4a2b3a12bc237022e176c027825715a236ec47d882b062e2b7212bcc752a9108de027823715be0f4412b8ad105aa049a12bc2a512be2b8211bc04f04b60b843ad8205039a2b84107c99315a508163e082e1081a032499e820b10221afc37086f7014248520ffc26d0d09067e1c9819e839f17a41ad416f8c422aba064c0c90d8504162b3810482b706f451d4143837625a208bc309041d044e063825c81230c2404841018f7e167a053c5c71b49018637d898680ab00ec102404f809e01840338b0300aa2c6458b944312b223540ef8a0f13c62c3202ac04f161a013c0308117141e2c5402a8ac5240e1ffc58d408f93c62e8a027c117011e013c3e381ff02de019c0538a25168e2f1c2bf94430b4a253c4e091ed16ba402c5d040a7822e07fc02789e70721023e0ff804f022e170c0478a2513522f2c6f28142811f056c4a791e713ce073a027c061011e029c08b8a29009e1bb406b8b97110e26c2027c16f011e029c08b80671696013c0ff8ba514520f4c5e680f713824c148718b6102aa1d0c13540a78ffe0182047c1ff00c2023c5e48bd103be095c514408f80ce05bc2a081ff009e11d408b808f0202029c5128b930e122e82053c08f022e17e4295806102de09d4033854103fe013c23a810101ae029c9038b8b017610c47d541018bc228ac5e78b4d17962e646dd88f311ea220c422892b0225023e08b81ff011e09bc5128ba1046e47b4478810084df023c0b7806107ba26f408b804f03fe019c053920717462cfc2bf8b9d260a438c16d8ba315e20c7c92540a7a46a0c6a047c16f00c2013c22281170ba607fc0338a2b179e2d345e58ba707a603947978b3509b62ef4299930521c6150c0aa81a10e860b6c1358b630ede0ecc36c84a309ce10c404780a71fd909ae1bc82f32992402a12bd2071749013e08b81ff0bc2095c0278b8313c2286212bc06102de019c0278b3b15da2e0c5c383dd0ba61a9c5c2942b2495013e030816f00ce09ac353804f0b122f1c57d843104ad09ae0338da684af1a3c92441ff80aa2b6c0ff8055131107fe02a8adb00c205bc02a81171416146c0338ac915ba174c0ff804f158607ec9258009092e543c299855b0ec60c7a0ffc05515ba1624567416f85fa01540b78ad503fe178416880610ffe05bc0ff805515aa2ecc28f8bac83ff05bc08b8a1e82df07fc13585e102de21fc4f0825684d70154aa442578b0a2f1a0ffc58500c21ffc0ff85bf04ae2f3c2d68ba284af015434141ff822e1a7a0e7ca2b280e28720b7c83f022f077c03041138a2202ec365889302de045c08981ff00b2272a0b7c50f04f636ea0a1c5e113c2322431e4125a7be087a013c027028504061fd80e50a0e3a6c20e88630b2a499464340f99a0a378c6b640ab8756528a030c06100aa4a9a030c0610156015456680f916ce2dc42f080dd16d236ec478927b09dd03e6055806100ce0f540928100815705bc02a80ab01f205be2f0806101ba0fb40e791ed115e019ca68891a81f301545628adb00c203740b780f9158e0fac19088af111233bc56940f980aa019c56480f91566095c572406180aa17e403081e682df2b6c5708ad3113e2b12053c0a7169903162e08330814f07ec57f4061814e2dc40538b0700c203140538b211e5e2da2030c0c50bc2029c0b78055160e2dc4030826b16ce1b2c2878dbb11ea24ac1b58b7284d72dc41ea92b116ea0c54a8a418d8b82145a030cb7716e217841ea8b6900c2372c37d89630b2a557a062c18d014f09ac05380c5165e2c545528320818b029c13580c502dd00963e085330be60092136c1bf053503160628b0100462c32062c5e10c1a22dc46a8dbb018a2c947978b8a818b183445783cf0bc20154136826f0f820aec29985f3018a0c04012c287004a06fc232829a86032c8c7978b7a818b11d42c480c52a3d0aee1fc8b2a84df47b43a3899d0e7d09b62bf8b31018b3cbc5d140a7818a029c1358b1517262944129c695174108b65e489db178d031605380c502de06945db8287170616245e341a58afe2f1a053c26b02de029c2f08067045a2c2c58181a51b7508b62f0860d116e23546dd8b3d0bc2183445b88d51b76) (ReplayFast.packedGroup 6 0x7600e806700f225f4073404b8f7e056c0c5401d803a049c02780f70afe012c5e68a27179e023c47881890245049e6a6804f803a013a091c1db15b9013e07b857f01ce013c0ed812700f20b7c12d8a27178e2b7428d8d9719ea1fda07bc04f003a14ea03cc07903b6039e025873c80f3007409180790246039c07b842710ca2594099804f120614ea099c1230afe049e0258bce81ef03dc5339235009612f207bc13300962aec91a804b06d22aaa04cc19d0aed012e04c85f9101e03dc3e08143024e019c206933d0316026400e853b009606140c18160830b096c1ef840d03763b542fb87c1267a1b941d48e4f1bda082c15984eb13e1060e47d882b0836060c6cd837d15f5060e5af88fb10561d6454d404b824e019c07b81430132007429d804b030615e40b08c750afe0b3450082e5109635b20c1c067013200743e0840d267a062c29d85db04b6060c37283270752393c6ea8ded0ebe18c40c680dd045e328a0c1c067003a14ec47888fb23da20ac0c18e372a35060e47d882b11e247b4033801d0a76546c0c285c10306057c68c4185831e1d640c28a86831f292c4258c6082c305842bf87f6831b23c447d91ed10563954a8d418b87be0e4c106819f05f642745ef878c824f007409381a51691050e00e8142830717042bf8a9e8287049c132818c820b290c0828bf881df2f4c0774129894610b2093c01d009e063c5e3818f024e06340c181290bee03dc37283e3137a0c9c3ae818b0b461d0c1848ba310862cc40a18e4f0c62099c749886d124a1ddc1d08b5f01ba2bec4c1897f047620a20c5c18f144d04a604c818f16e6062c13c87f70251060e0c7809916e6013c0c78bc7031e14ec51385db05ca146c0c14129825205820d2c099031610a20c7c01d0afe048a0c6c099254d062e025804e830b212c68e41838bf604a647d882b08762bea093c0991a9903de04c801d126e013a04cc01d03b6013c04c897d0ffe026407b804f072e012c2d285db056e17ec47a892b08062d1c5a48145139a2b9a07bc1db0ffe04a4027804b0a76176c09387010f9e03da0b0c5db0afe14942fd4129809e14ec03c804f0a7615fc52a81290bb64ca428d85fb11e247b471b8099009e14ec1848403028a1c3c3f881570afe2d7a0abc395031e06146e0825b05be0f6c21992591835051612d82df098d04a60278127834a14ea091c53b009d02663ff81db009e026400e804b0b4a039e2bf8b30813302642e1801d009e012c2d285db024637942fd8c8911e223d456d8ad3111224ac07386ff0b561cac15a82431585048e00e8a0b143a26345124099966600745e4872715be2e9404c830a822f2a04082c0e701c63072077c0ef14d50316295852d1a161972061c0e501c6335a048c183179e1e0c5b1407387e60fb468840238fe236e200ec1df003a2dc404880231ba22dd45b491d911e625444768b728047008c00e81d9159a013c0398b2116e22da41ea836901331bfc2ca81ce80e71784170825b0c261d6c5b483d5169e2d9c250869507e617044788c4d24f62bd2011c01d03b22b345b88b7700462ddc04c8073164102660278b7705c2096c3ad818d16cd024600e81d9159a17845b8804f16720f7c39e809116ce17042878dbb11e223cc8f688c912a202645ba81270d8e0e6c9508c4d0e86037406181171c6e2d3c99a8c2881870f7c170825b281602845b486c1097202cc616409981222d9c59c804f040a1b5c27f8b6881232ce402782a50dae2a2463a89fe8047374428b401d812200740ec8adb045a00740ec8adb0122013c1f180230b822e4c06686e5150a0262011c04f0046041404ccb2f07da2e845e38ddd215d008e5e5802302462cba011c3cd05c2096c3ad8b9304a623c445c92a516b9007604880c301320074a8495030046031455880251c2103162e187c8804702440618099003a170c5e894db04ad007604880c30132170400e873d004609741a340238132013c00e85bf0bc20f34062802317362e8c1c1857f09022e740b88412818b297c598857f16560094a8f401d809e17042cb85bd07da17840dc83cd05c2096c3ad8a03003a2e6430987f707422d4caa9848105e60584458817119aa05142f993590dc2310a00ec04f05c2096c3ad85c10bc22e2c170825b0eb60f348f586fb01ba14f400e837516a502662f083cd018a0264094815704ea27ba0abcb330f9e2c92094c099018a1dd428284f707da0f344db8363174a42b485488b10ea625443338b9a813303141e68157009e0b841f685e1019a1dd427b850506c62e9404c93d508f5031602780c5079a04a40abc2752ad104a608285e1079a1b94094802313de30c427b83bb06c504a61f685e1136e2ff4598410587da17841e682e104b6184c3ad83a104ea0ca2062c5e1079a0414062818b164d041602782e104b61d6c2f0827529ea17ec06e88fb003a20ac4908b5513262d8a061c1290b82041439e81290122030c0ec8ac715662b4c56e8d990afe22d456b892b004a25dc56741298122030c1e681d9158e2064569410583b22b42062c505132627bc59a40c3809e0b8412d81d9018607343ad8ae48187013c0ec80c315be2b4c8ec88f312a223b456e40c384b60b843ad8ad1041e2b843098ad302ae2b2a048c105018a2e4c04880c31792170c2f08bc709f217ec57c88fb070e1912062c1050122))))) (q (q (q (ReplayFast.packedGroup 6 0x4418543218752173c185430f800e4b442f684c91d090b4e9fc940105a50bee3f487eb0bce0fbc60642f7821e043478642e580ea4b2216fc3471f6a12cc7db40ad815a1b1216ac53327f50ad61f583211c2e33ba14dc5eb07f647b48f3947b0fda55540b8877718f609e2143d33d031506ee23e81a5970a06940dd8b87050e1ff45c44287834a078c5b2828712ce20ac3ac8aec850f2e0c0d281dd159e078450c9477164617ac0f18b65050e5554a0e8b7f0eee1e0460a8b50850f06940f18b651676077456781e1053632520ddc1bb16ca078c0d241bb850e0b7c5c481bb07d20fb45a88db1159d06ee0dd8b23056a2e120ddc2df17120b543e3921917062e144c58419014e2de44588b7d12a206ec14d8ace83770a1c0d285ef13822d4429985cd170610343e081bb0b76129417b89bf25161d0c0aa8323255e009c3648b3b242a2c2215ac28705aa28643e39219034a0fac85680a711622df44a882b5159e1c0c2c98fd7095a1d0c3bd8b3a85bf0b7c15a8ace85bf0b5414d9526856b07740d2428796fe069416a828705690b560f081a4856b0774567429b915e47b450c815f16f50a1e2f283d1143247c40728b7a849f1174ab9845a84571034a114157a41a195c2e292bb09461172079c0e904824d2a071c2690d924562062c0c501c6077c179826481c703140ed81cd07a6077c3ff910b031a03cc11a826501c608b434681451dfa52440ab82b5085e27720abc42f290d03ce0c680e3045a0f640798145885e455a071c385053503160ed81cd07a6077c1ca83ff0ffe0314885822d01c605140c682650d1a0e148ab4145a92206344ee826481c70974115828705f60b940718385049d03ce3468264818b07340ef825d07fe08b43ff839507fa076c1e983db05be096c1ec81450e1e1fc406281571b0a14ac117881322d20b9436382d4818b1c3c12d82df07b61afc050830f0c62342c32a8651018a08bc079414587fa05121ecc2df07b6525c385864907b10ffe13781db03be0974152822d240e08da1fbc5d304cd0f4e0ef830a8697077c12e42f385e6203217ed2b310610bce0ed825d00ca0a940e7826f031a0fdc17e875705e60de46d58df904ea2584071889b046a10c41a583ff115608641e988dd04f5102e03892c887872d1c1e18d8d0ea635f2201c15f046d041e0c9879306064d6408343f9831a0f3413a43f7839e09943c0826e87e70d247ee43e18e3236aa057c0af07910f76518938c87b34dfc37743a7800645fc38f916e8247048c1d38ca887ab43d487243c38e9a1d446bf43bd8d1a0e143db43bba2ea1c848be43b1a2e21c7c8b943a98b9e00421d3c7c70246325c3a98c5a80a3313c4df805123ed04de22c9007026d02ee05d827a83f315240fc43a58dbe27f21cbc04726ed0e46a3f872b0d1a26e21c4c58d04d50dde35089f50d4d0dc68c9837123421c8c8cd4371a3260dc4390919886e31c7c8c9412f99522f8c6398c51025e323a1b4c6e306d10dae1b58f21200608ec7fa436b86d63c6c11e8f1886d709243394369888e4c9a1b1c009228253647a2420387a2080a1adc40914d10d561d5945c869b173c52e4307884a0cec3298306868f461c8c884b51f710b860f082e085c74ebc03a91fa85c307641708235054a08dc1718275002204bc16d42038aae080a194c785014d0c7e2b089f50c02127218ec3931b250ade9ec845b241a277a13dc2b7158a077413d42b784f60c7c507831d163620041948b0707da0adc20c433186fa1e048ed431d84f6078c58385eb063e283c58b8ae3070e0c72194c27b10021ff492a8b06863f078413d431d8aaa2c3215bc8af23da057c586429b856e0ddc14d431b8c3a40d218cc7b5057503de0b080f680fb01f43f182a187860ec405086bf054220ea18bd2051b65090e0de81bf0d8908be6aa824309fa08ba00ec275003a0c2e032825c860f0144230430583be203a119c67f04650c063da807e839309cc0e441f988fa22ec92b82d0803b00740fc4011803a004217ec01d1a5101fe00e807e85f7007467242e5803a361a16dc01d17850b5600e8d6485a300742c542cd803a163a15dc01d0b210ade00e8d24856b007469342b3803a2ed2152c01d15b10a6e00e8d06850f0074684427b803a2c4a13ac01d16dd09be00e8bc484db00744d1426b803a2e42133c01d1755099600e8bc084bb00745114257803a327a129c01d0a39090e00e8d72846f00745cf4235803a2cb2117c01d1ac508b600e8bbe84570074619420f803a2d6c3fe8b630456083c50a8acb16aa481c5ae422b803a07745ad420f803a07845ad420d8a1a13f45bd41078de21d02064c019002e0324083420b90f615da04cc799013108163ca881c83ef1f0c3e28334839f00745ad41cd803a2bda0d2c01d1701067e0f0818f803a19ba0c6c01d168906262228ea30fa6156a0c2c7f1046a10b20b0c16117f61d2c5ff418387da374a0b0c74d03ed050e20686a90f32301207cc3ed083222bc45891ed12a2057c07c8d78826704cc45f919d0f5a472a099c7430f4a22fc3d9919e824f455c8a9847d003a455c8a9905f117615249374123824632643a68c5682471d2c3a88c5c81ef23fc61d40e78f5e1ecc8ab4027879a009a047c40504564f1c5ef408b8bca06e43dd85c70a6101e60878f3280cb0074032406788ea022a027c38914c5) (ReplayFast.packedGroup 6 0x46e0d293af21c103d60ac8f31091a438426d84f280b30564798805900db10cc35390e480b306bc82281591e6200bc02c8671091a124487080090a92063c259939b21cd01660ac8f31035e4114017800b2126016c872807f21c2122c00480592676095c03388332686238c48882bb08f6152c39183d521d61274873405982b23cc40d79045005e002c849805b059a237c4739381106e4f4c033833f0249002e0ac8f31057a43840d281cb21ca124400480750066002c7cc811100b20d5c11040599322056479880591fda072c872867100ba43447738e4700ea451c16589d907960af487081a5092200240058f99022212d403680f505324fe2036c1d100ea0974036927f24e101b612e8a390326078c51082511515002e0ac8f31057a43840d281cb21ca124400480330826102c15d88e124da4b6c6ef844121d618fc873806d0ce201d40ac8f31006606944c88e470442002c02c805d1fda434416781471dce451c822811b06ba0b2c9f6825d07920c240f187dd053a0f92209c1591e620af487081a51066238c20582ba80db043c03643579066238c166856723f50af60e590e5106a072c24690e483970564798868106ae072c48884e90825072e15e847f02b23cc421981cb088a1a044c88e47275a11ec31b863521d6439c268836109961364004940d0d720f52274c1591e6200bc275441391ca4d0c0ac8f310866104c24cd0d1059a159c9fc441382b23cc4219805d00cd0af60e584ab02b23cc421990e108fe12640198639224a494423e41cb82b23cc415e90e10826072c868441388264f7a24cc1591e621a041abc21f04960d5c86f447f8cc60d9642890ec857b056479884330d0211fc34d9045091600241b290d1043e13a415e93430c6a2444873847b27ee0f521b2c1591e6210cc23f848b0012195c34081a921be092c1b290ed0cc612649d6847b0c6a0f549fb90e689330564798824b0866122c004890f1222238c9a1831928c215040888461009a3e6223fc1591e6243ac31b80750352437c12582bd21a24a7c9ef42bd82b23cc4219866509de4eb20acc159091e0af2205c54909d50d662a482d0857b0af4870406d80da3fb215ec159092a43940d681b3208a0c0486f418f8576495c21e41778bde3a120acd38d02b200244cf90e90ce219ec33f90e521da43440dd81a70f524384849849921ce18d438e80f302ed05661f9842921c21854872401d803a43940ac87b502ef06cc86f401d886e05dc24a801c82ef10dc2b38177092a3cc415e81af21be1ecc875932f0ffa18ec0b589b2803b00740bbd0ed26761eb42789092803b10dc0ac8f310ace0af40d790df0f660c140c790eb136600743ff932e82b310dc87287a921da05642b38f3121ca2144849867b02ee1ebc3da857b21d6437c9f392c3113a1ff419f839321a24c6ca35895d21c105de8728f3102ee437c1258afa82ef3cc442890e502ee095ea02821e82ef424c2b4843302ee0d6486881cb04ae4384245800882ef31ac0bb81dd17c5095e19f839507260774a358c7318b62f8c43c83cd2686518408791f082b32144849867b21ca159c12b87af0f6a43ac42990df25862274874833f0726434433081b302b2018c10f90e7274e18d438e9209121211fa12bd0e504ae123c870807f035a411212bc56727f2087c12b42bd90a2424c02d848d21c200cc24880090ce241142a4860121d6377c46188c724ea238c41b93ef057608843a6810f1fda4e6c20590e721d212cc38f82bc89e7401487544f18352437a277c911268613a4275c1a12089139e0d79044898f1cd4263927289b7151c6ef92570575131e1918770893b1ac424e44bf83e60d248fe430586460c1418544bd802e117a25cc2d308b64752070c0d526aa04c493840798012038403c8fee895b113c2564287880a0a1a25bc935074912b6169872c87af0044218880e86cf0f5c13d4189888a1efc0c481ff0ab6128c0498366893b19d42e241bd837e06f413b4497808e093a101ca17040628a2244cb8b1742262c5d2448587da27945cd8ba324422e92095c5cb0255120e1f991b0890353ec97f83988807100c152447588ea1a4a23fc4750d2d0b4623a82d0859b11d4166444188ea110221ec475087911f623a929a857711d415d447b88ea1a72129c47504a5069623f81a48107020c0d240818102069223bc5030349116e28081a488af161c0d2444f8a32069221dc485034910de2c081a4886712240d2442989060692169c68b0349097e95482d281e7199407940998be60262061c0c304bd032606494e48633122418c416f8c5605ba190c32110e908162f98204884f1ff419141b983721b52080c6e50201107600b896a820b4a749f883ea81df03bc08243f388ee06921c4c38905b50d0e27a859b09e10b9e17383431fd20d0480f434386860fca173cc8b20110b8617382e105d9061e2998de726b2061c0ff41f583ea28921ffc6bb0b7503f62e380fd0a9d0ec61d88a24833b24d43c9873704fa12940ce43b1a2d60ffc1d844138cfe01dc81843618ade15cc45442cf859e0d843c4440f9ea23d4c3908f5687ff45ac390872322f10bde8088f53021e459a09dc67f00ee04ea138d48305ee32847c341f583ea09c437f8a6c87fb10fc12f8a4086ef0ddc1f5c437093a06921edc1a50d4e10da1e9c50b03490ea625b93fe8647)) (q (ReplayFast.packedGroup 6 0xfac05c8799001e00440f0802d278a034a016c799017200440f083eb005a086c0478393141a046426a408fa246023c08f402d8f3202e4008860303c607843cd822d126a201c17783e31b1500460628011086200b2062c01103be0314aa24011901200440f3422d8326003c00685ef0c0a08b463d879b1df211bc00b86a502af0fac0ab822f845e3b442198dbe845f10ec2148dc2845b003430285ef032608b42bb935b0a720db41c981b30ee2195c1ed422d845a1f5400686050f361a9477c846f07d6005c15b422da9ee4e343788393001a18140c981b528324f741f5404f808e0ada01bca25148e2924516804f006e2932112c3e9140d088608b843e841b078c00641fb8bc60fbc8ee941c83b702bc1ff41d9a8ce1bec91d41d18b9a21c20e7c44f041a2e4a08bc117080e48846688ad4839b30246968d11121a34720e5c66b097d066e9e1917a831b10842a9861d0213042400f846e82e30fac0b884e28307038c8ef41759ab6371c6094171a4e21acc01841598c0a0faa0a3c1e107ad051684d8f2b0476429a0a1d0f122f61fea057c0af0b7504561a383a905bd042630f84510951038e1e7827a817336b475340b5a01e0fcc8064065a16e10a485a400d81c60034008880e801b003413780e304ba01941fc8275046e477c116400d816a02e411680e304ea0974032818d039a0e0420d88b3104a22d449588b112a2003413d826b0712144c1f1826525ba056435f87430ea20fdc3ef40b9845a097405c8509046d02e612e822d01c609d4032818d039a0e0420d88b3104a22d4495800d04f609944078c8102b1003600683050319003611680e30172003440640b984ca038c13a801103b20b6c0c182a4801b038c13a800d039e02d49c780dd017208d415a82368173038c13a8265070600340e7825d016a106c45a8845271e0374407830904d208dc739826b0baa02e40cd81430f320eb4357942b024a073205cc25d01c609d41328383001a073c05a938f01ba08dc20d88b5108a39cc135825d01c609d41328383271e03742fb82370a12211c059841b116a24ac40780b9099e1bcc91281cc81730acc2fb82650f2e3194465857b04c6099c48f83b305e2514205ac0e303cd003613280e304ea042411682db0646063449088af112e49ec8f6801104ba20340a2840d001a52a447782b30eee17cc3fd86f3046e100c2848c9b01ba0d0a006c10901c60b6c00881e702e205141558109045a038c16d801104ba203413a8323031a24844598825116a24ac422837504da0704492823701ba14247398115108e09ac00680b9016a051c40b882107222154439861b0df205ec3c18983077a08920a3c323031a038c13a817502820acc01383150ea2099a0a2c33f0212038c16d801104ea0c8c0c68921115e0dd41e78269046a0bac12a814507e20e64741414581c609d40c68375067e0e6474341098f8e203c071c34b018a10c4032818d021205140e7826505e60de411687ff05b61d3413d842f01c505160e6814703b6004412e8265045a1a34191818d070a1ffc13782a528ee08d4218814507b209ec4458124828f0b6c21880c504f607340ef8395061606340fd8125028e373c4988cb50ea61584133417988861d244d341598d1a32e20a3c00b11164c9465a94471eb2092c8ba413f8ba2138209ec1b307d504960fd800a82373d6c087916e815b10a4788406d9e1e10cc7de40498b9614cc05685ba805b086c09e825c803b1fc4238400b82b23cc4036801d00160564798805b00ba424c868802d21be394c87287a906c900b60ac8f3100ba434433f805b2126002c3d987ad21d6207c876401d805a439400e848d21c1007621c8147024a002c02490ed0f4a43ac3d690df005a439400e813f0986124408d827d1aa2137c21792ac828f049401690e50922002409f822f04b904fe01690e502b23cc424690e100660494005804921da1e9487587ad21be00740848011044220cc47182d106b215041969044824b002c024802d21ca00740ac8f31024a150416888e7106e123487080330236088463d81090985049601690e50016012487687a521d6192c3d690df091a438408d81af2126002c87687a521d60074723904506b2180c2ff81e111c2130c96d827d27de1cdc9ae411b8016012487687ad09e1012601690e5001600740ac8f31091a438402490eb1bbe151c02cc8c311c60b42024c02d200a4392016c00b02b21a043da87a921be43b412b800b0f6a437c00e802d091643840fc84e6805b002c3d790eb0f5243b43da90df0526424c33d87350d0200740ac8f3107d64e8c32b9045005e0504033882f10664e04471817f05a20cfc2a0874f0ed61ff4263400b8016424c02c90df005a0cfc1a093df21a100b60ac8f3100b2437c02490e5049610cc005909300b600b4033882f1066482447180e9093100b60ac8f3100b2437c02490e50866002c849805b000a00b40198f9921c203d42b3848b0012046c18c85411d6e439c31a872301e64fe4868411b80b610cc07a85690496237c4739381106e228c0bc9461071a0e2c08794e881eb0d44166404980b2437c0ac8f310016424c02d80f521da4cec1a2811b059a123424888df11ce43840049209270220dc0198689139205fc11090d1208a04fc088810f00ee3e647f680491639046e0ac811b1e6103d60ac8f3101ea) (q (ReplayFast.packedGroup 6 0x3220fac1dd033e282c0f681dd15c207d40ee820d054a2b3456d8adf07a22b444c5892d07d21bcc3548aca83eb07740cf8a0b05060b5414182b7047a07b401b81dd041a067c2b381f50f82118c12181ad034e12bc247820f0f322f5468582ef024d090e15b83eb09ba112445482431bad0a0e15b823d001e1a9c133822f11520faa133c2b71df212ba0fac8070fa607d211ec1ed03ba08340cf86bf0a660a0c1338011047a2b541638457181d0b1e56a82c71482290c183c22514690b1e56a82c708ae30ea163cad50b8e533c4ab892b15b612b456e428383ba14cc56a81ed006e067c35f89d315c20a945058ad115b62b7456f85c90a261d2c8ca92c484cf14e4299803703ba15b423184651a1643ec133886702662b72133c20d0a720e9440385331a1643ec2b6856f0b6a16cc2d0803703ba067c15b856715ba04cc32494ed02521aa4175929503de1e9c6038a350a12300a125c205020508f61528ae083eb30e45228c3d183e142498941ed857a07740cf8a0b03ba2b6c1f786bf22322b4a0dbd1df1439041e53b8a75146629e453880c587da029a050c533064501360268429090502161b1836b021a043c7888f07047a3c2201bc0a10d4e02840d983eb041a067c01b800f010a08bc26581770ca60adc4548539042209b49e18a25035e099c06286e505dd03161f585ed144a201c3b5923717ae2874691845b018a10cc8dd40a1833e0adc042826d035206bc0d981dd041a118c14183eb01e2132c32984dd0892119430581f7005206fc45493c30a720cd410886b50162040c2678806806f021408386df0b4e00dc10680a1073103c61f587bf056e118c2248465074a4c5c1634037835e021408387d305b61b940088463006d028604281b307d6137426581070fb21f4c37281a9035e08340cf86bf0726038417793df29fe2f5c050824b001606dc76a80f1074a118c0f64107841a201c3e08107056e021413681a9035e06cc178853325160b6ca2c93050cf64eac2298156820f06a4106808504da201c10787c1035e06cc0ee819f020e0e4c14183eb03ea132c32982110bda08bc9e1876b06ad0a0e32485a6820f08340428107100d083e15b950483eb0fac329821104da0adc3e084cb1b221374231846508920cd401480950d6a02c439d8102820f06cc10682b70732004408386a90e16084422383ea83db113c23b8c8c826f262c514410187de262ca258aa8810b06a40d781b303ba08340cf82b7010a09bc15287d30fb20b6c09b830703da194c230801908c6083c1ac8cb7050614e449a93df0962539408083b91bae0b7450d8a25143a07d427d8ed886b3067c10681dd036606bc0d48085060e0bbc107c26f0fb21f4c16d813708c6194c230842503da0a943df86bf01420d6437586b10d6a539410d836506be282c5138a2b142e1a44107436583ea45f40058fb11eae419c80990bb03d2016c189814113690d6635f80a10ca6118400c82b7196e14e40804307836602143ec81af0fa60b6c09b83eb05ab118c9cd40f1a0c603c485a41b79f6645b40888f58826f09bc09b83da810b06cc15b80850d4e08bc1f5900701930ad416a40859bea06a40d981dd041a095c1f5865308ca07dc37386b306b20e4c9ef8085056a0bc422680952785021637683df0ca61b9c35a8f9d036e11840428307019227a417043598366095c1f586531f3a08341ac435d877645b21acc3990d52201a1abcbd7246d051e0a38f3686a3051c177434d85661fea1a5c2b7257507866a18c711a7e0dfc0088d0c801b07840064347990a00320e8c1d100190d161a6800c82e305c4006432d892e0032070c0e1001904ae095800c86474d8c006417782ee003209dc13b00190a6e14d800c863349c40064315a6aa0032127c24f00190146028800c86170da4006430594ca0032179c9f900190bc663d800c85bf26fc00642dba3ee0032167c80300190b2e993800c857b23e400642b78bde003215ac5cb00190ace2f8800c854b1ff4006429d900200320eec1dd00190a66290800c8527180c00642758bfe0032137c5cf001909b62e6800c84d71814006422b84560032133c08f0866103a0fdc77f03f5099600685cd0cda3a7c8e9871484c701ac964415982b2003212ec99b090e3712024c00d0bde012212ac00b04aa24f212bcdf52735095611c82451e7d09463e0842d030d092e1f580d5043d08de88f823b1e9d06560898194846b4054087916c845b01c493f41e79fa2043c83141e3821e3fb480890151fa23f6c12480f08253133c09493c283c3078c0f08a2683c70f44a8688af23da057c5d141dfa31646740fc90748247003409181e3100d073e1ca8806824700340ee8801141227043cc86a9039e06cc9c99213256a0b84378860506ee046426a8123230245d43d4812e839f064c9c987d0823f0f4c0e78a2481ef086c1d840c59efa10a47ba40b9886610a47a8408f9ea610ec8b3404da37606ec8d54037a1f612da008c00d0c0a0042016cd2301ee1d2c6684011832600440d989ce802300340c9935b00220db41c986a707d604641ca83730bb208b40ee81e118f600b42378017056e00dc24d83631a46113c1e1403795d62b0c2428a0c805b04649ad836d06e6187433b845f08b21aa4a72804d100e48cc19382e10436002c10f803680234d6c3cd85710ada0cf423786a7045e) (ReplayFast.packedGroup 6 0x118c2b384bb20b60d040318089059a1ecc3d6908921160a4c93993c3094e0c82044c8e111be49b49c0939f08f901be2a481f9007a0b44470926d25b6110431986470c7e433488893ef06120852027c1930ee6048a026c1ef18c231a42848a4a8093495c166400d94822af40068a8e80870ad415b804d008606b40d0816926b219ec024800f0d4e08bc0ab93c307d6042402840498086068415b93590cf605a40b1816b035a06bc02682b503ba14cc0cf801f08ca188c0df804f07d61a6c22581f7030a01249e18807094e02a43e382f3066a1c441e58ff307c61cbc49a806f04e202245c980bb1f8a363c61a89ad1aed022615b8089023e142428982a902ea22ba044cd5f26260024051832b1f7d01be5128a1b06e24c8427d9313144d013e0df867b056a4f8416f89b30f7e202c1d94043809a14cc191804f089a4f842998323009e113416d8657056a0adc231848f08ca07dc03780430aea02540da92bb094e24e4014839d032e0a943a7406f85b614cc1918657009e118c0fb8465091e113402682b503ba0adc0cf801f05e206a40c988cf037e4aec253927f01520ecc19a87610e7201bc044820105c20ec2044c807056e47e426781db07ca046415182c3138901be4038533056a0adc10d827100de47e426781db05860f941458d1b15ce0e84575406f84024a5403783fd039a2e8c80084fd00e714245c9406fa3c623f4086810f140a3c4c38f8f14809f14cc19182db009a0adc00786a7065a04ac1178019002e036495d404d8a660adc026930505b60c8c00786a708a6061c33d938d02ad013629982b5056e06b40d0816b02c64d6402690e3088a06244d983ea809b068415b93590cf605a40d68533033e007c00786a702ae08bc9ad833d07d605dc22893c509460cd41289241100e0bcc1d583af05ba0bb407b401f856e0324057801f0a66438ca5a82db001e1a9c45481ad045d00de0718f1e803f00dc064801f0dbe169a01bc089015e032400f87d901c2013c02681a7035a004437282a503ea00dc0ee820d033e01ac9c68ef926b602c409983190166156405a80b70672030c17389f700e601bc55f82f91af501be0378a1d03062a3a037c44f240e00240378d0481870a946978a871a56481c68e40b587ba030c05a40e18112007c3df80c9006e0fac11793d906c20e5a044c01f019203c4064801f0f7e0adc0d681a7012e118c1d285391aba04da00fc20d0192007c37180af0caa00dc324865307d606b419c8227100e07d40ee819f0ace0bbc005812720d22d1c08380890266039c3f8835c811303e467b401f841a201c00f808901c2032400b801b003219dc237827708920dda070c0c9056e235c3e080af042214e40a681368113032410682b704da201c00f88d70f8202bc0ee819f045648dc08183b50e82342c0588d91011237c2058c0c9056e16c426584af0ce20faa044c01f0192033c106880711ae48dc1db83ab04560c6402982e1053d01f622d84771449007e07080c90dd2491c25186b5003e032413680b1002e083440386a907ca00dc0ee819f01121fd433c82ef00f9022618d822b05d64a5404440b1808a20546e7817081130c6c9cd85270c8604ba00fc20d056e032413688070f82128c6c886a90d6a0f9418d80af006e067c0448167042e37cc20687f503a60bac00f88cf005206d4232938c803f002c18d8567003e02c494a93152736149c093864320d2316a070c20d0192201c3e080af006e07740cf935302de03840b380fd02da491c1068807015e00dc2b69237076a0eac884416d803e342c1258ca281fb00dc06480af01c20834403816f26a600a407e84691a1503f601b80c9015e03849a988cf041a201c3e081670b6214bc0fa819f0d7e034418c843927b209dc0da8155018a09ec0b6819105b203f45b5419187da0e8c1e385c7173505b65ba83a3174903165138a171452031450f416781920adc09bc101026d03860b38e7706721ba425180e0826f00a423282670d4e4f641f5410184da06fc91440af856e03241368037041a067c32887d3100e1f0408090fb0de24cfc3b5935307be14e410781a103220ccc1048ca300524c5c0e980ae8203083415b80c90fa6201c3e086510a66061c3ca931d26a627540b681ff0d4e01ac0ab40c9806e067c08080c913a50406080820d16ce067c1068101142e08340808b69020208345b881f5041a040409b84c509fe2ddc5908205273504de0cf820d0202047c01b931316e5047e08f8a1b1726142469a411f823e289427d8a8c823f144c27e8d3a81931f4c4a686ed019205ac1ef83bf09820a3c199410183ea0fb435f8101023e04dc24480e50bd2057c42f886323da254493288af29661bcc23c8bc9179a106c262837d17a21aa45b0413787da105c20c88af23da3a6c244411f820207d4152811f17262e649038b8a823f0a9408081f5023e2f3c5d184c5178d047e3e9810103ea00dc35f8137047a2e840af83a323da09ec457811f0eb23254573423d8a2646543964137820207d41f68927125e47b44158e9b0c1a325413d811f167d040601b819f0d7e289450d813702021f4c5138a2b143a13ec8ca8724823f1b8436d87d90fa600dc0cf86bd1cee11841bb81ad066e169c17f9313066a118c08f4101833e04dc50d8a250d7e04045154137833e286c51281f507da0a9409b40c9856e)))) (q (q (ReplayFast.packedGroup 6 0x1be03d806f00e6286a03dcba1143a144c5c5406f89f613f451240699ea209248b340639e5206ec795405f8946129419a8469005101462a2925f137500fe17789eb05c100ee09c8a408033005413583f3034a3dc200ac019007e01a4031935b00a2017c8a581eb00ba01bc0408135086a45c42f681f11266558416d90871f8611ac440821d21e245ec32f90cd205a00ec00183490282027c00a406fa6b6452c136807b033e10ec8dc84c900aa000c0378881098615ac866406f8cd601ec2b382b70b7615bc866834903e621dc99688eb27a60f048439419238d017e9d78051807e1a9c8d74019807e01a4031807b0032014421d91a880a3067c294401998aa0adc02f824f0032005c23780d90c3a116495d805080d33b94764864d12f1018e01f8f6b28063de201fc07b0d0210cc7b58dc9033e10a47b8803f1f025064793806904da132402a935b00063d240318567056e0c3c2dd81350ade229479640698cae209c22e8019002e315406c834a807f10a47b88dc900f600fc001956700aa19ec8bd805f08de005c127405584da13240cd403f88523dc40cf8dc90d0201ec398805504da13249ad8f4900c6159c15b830f0b7604d42b7803f1e59018e26188810ad63cb202ac7af1b921a0403d92d11e76311c2a0935b026a01547938c55056e017a01fc7a3007d017e0c68fca809311b4235861d0979011e02091bd08663dda020c42908763dfa01fc731039500ee8a5902d0562471201cca0514490006000801d833e011c03592e6802b205c4398228800b09f435b801c8003069c0d981ad03ba067c2b3800100224f7c002801520d64304895803906923be48c6403980c644bc87781e9028201ac04d80411f6a00ac9eb885510b2205c43c809f2032520415782ab0076462200ac005033e01ac000809b008200ac00893df225e06b40d381dd0ace005401c90d5212e3e6c0f5806302820d040bf885510b2205c43c809f1fe2520415782ab220200ee33482288073067c10681ad034e02840008011225e4f7c00280150ace00e422b854b15f6091c11c913727ba44f200ad03b2092415c11c834115d100160cf806b0002026c020801127be44bc0d6800510ce09ac00a403983c200d601a838706f6348201acc6306fa325a00ac1bb07e6028400f800920fe0fcc2a4830d002a3e940e49142802b08e4579400590ce00040dd83f303660c12000c06b034e06cc0d681dd033e159c24a80970926007c000800500de41b483884b3002a3f4c01a80a3024e09a4837863909660a348238545007e23044638919104604b4935907312a6415201ac2cb1f1e043450d4015a0e241bc836872327660b2c5c940058002124c00f8495036607740cf9183230a461c391800520324ecc16581151725001600081b3092a4614249801f230e18d40d6906b034e43040a091830e463aa40de809708c60284106819f056e159c02f8005002a1ebc3d481df231a0a4c2b693c3006a0cfc0cb81c504ee215404e81010152205c08a8fb5021a25ba01ac0dd1d52460c9ef930d0e9e44ac8c482a50fea3f8c37882d713d2051a00ac2cd01ea239419f891127be11d4332912a800b41ac2b3803500763ed487780a3051a049a000c493003e06f404b849508c6069c0d681dd041a067c2b380050072000476290c50282005489b81eb0682018c9eb80f510aa1ecc3d691b123660a4c2b693c30092205c01a803b1f7643f405482b926f9012614981ad013a09dc0cb93530e9e0a9408e40158ace06b40d384950926007c0028039033e08340ee8097037a0004862814108c64f7c19f819704ee027400a9021038a017c42a80f50f6646c403490fd03d200ec40b4015892a08cc8b1400188c6159c3da82cd11c2237c96d92cb24124e0484c801521fe431c0a080e922724f7c034833f236a4f5c188854b0002057200ac5670f6a0b3446f93812412124c31a80490e3a1c8c00a90c301d244d2024c5670f6a0b3447092cb2132239448888df2702124c23d84750482185c330801521aa428c89d911f028221047ff81c500be0dec0bd804903ae00d47d1828d0145012606f80eb15190056035856727be0cfc00a81c52192254c85940158092403400a9164809308cc97c9022807341dc83c903b20f61c8c3da863501e60b3482b88e5122211d4330906125f241f2002c493003e06f404b849508c601ac0d680a1034e07740cf856700de01243da8639059a2384472926d259624441568089012a001422091031c0e00240349058800b159c3da82cd11ca244415688e1122e00040028039015e40f482c93bb01e902be31c8723096611d430886610da609a40518f951f16254c7c640a381a2035c0548314812b159c16688e124da18e4840905d209e410489f93df00d23e4c19f908d2766151c7ea844100be001407a40898c72091c2a2803f24d611ec25582690d96035c840913f1f2501262b381a7092a025c249801f00de06f403581ad03ba08340cf8e2320fe421c259863f00924224044904d0a8a00fc46188c711c6208c16687ad20ca422c1498735278649fc04a86f10ee20a943ea81a305de0b8491f815b080a0afc97b82dc812b0c249a9820704ee09cc0548f90811306b42b381a7092a025c249801f00de41fc8438049211212cc81f81bd00d619649be8089057101264e187b300910226843863f1c46) (q (ReplayFast.packedGroup 6 0x4d4c1cc402d8c960d1c1a28299062a16dc4338681019a09a405982f505c647ec2618021041a201c01681790fe2099401a8373008a062c0238a17083622c44a880c51479011e1a3804715aa12145b54047808e106c4588951090a271a023c57b16e501163798095008a2eb4023857b1a91011e2428ada808b011456a84851a7242f46864045808a106c45a892b0e5612142848ad2808b15ec6888d3d217a303a01ac29923f612ac7048e01036a0db4a778309008a00d40288a1e806b022401a85091a7101165128d7d1a82347c1be8050805b0bd41a2864b10ce201c0bc8045044625b4016404585c2103401f4041807a031c06680cf000e001414c804100d600a410681b3035a00040ee93f904c64ecc321803f052a0ed46698120808300f40328004807b031c067800504da0074223848d099a003c9fc803d04ba071c4cb823b1ce900f600e8007000a123413680cf018e111c266800f27f2107c222803d08ce09d404b403d84ea09b40028299019e031c00e8447091a133400784730c4a197c96492890052001c26e93f9026a0d8c4898d1b083e033426184450b7607940a7814b02a202ec01e94c307320c9c1ad81ce807b1c8c31a8269000e001425583df06761dac3e38609144a247448b88db1216094c23a857b16d607744f28ad4801f0adc231846503ee2242003c00504da001c022844901aa011c26680c7001e0adc2328890801f011406a8047050a558426e8005008200f40f8832702320c942248447088a0074009800700aa003c2399401004214fc02f880705660c5c9e2405f8bfa0a7438b4055818e033419382990cee119c9e783b121220f9c1b9820d03ba4b0416b82210b5d011e02280d5000a111c14c805308c6119c023405384da0cd46859562808f011406a8005008200f40f88327126604642248445003a004c14c847325924f3c106819f03ba06a4023817305d2014c08981d3100d014e0cf80ff05ae16bc10d83fd01de28fc3a58a1e808f0834136892310e212040144045800a0a64020813d0079010614c826d0ce2123432783350946474c0988318807b067c0028299008201ac2478045000211cc30e8213002a00f2020c20d000e001414c826d07d6004c2238449023203541c791231c7602341ef827f124621c49f28199066a19dc33d846308ce42441708945058a02f489182e104560aac13c8041012201ec0394041944a02241b84015851e0a34165400f866a26941094005833e00148978014800b0014353800f0002005600280118d4e0562007d35b253a45ec440820d033e09e403180bb0ad606ec2198f6c800b4ebc0cf801d26b6017c00a867721e2443406b80170082014c20f8055241a126c007826d09ca443403a800521e1003e00e800f244e4d6c1b1841f221a01d4878826d278610a421d80471e8e05143d283490022030a02ac2b708a218a429981f72789014e32d85ed1c7618a2020d10d002e43c415b801d26b60104060830f071e0a5c49982da8083134cac4910d00ea00749ad841f1a3601549f9842b1c320f7c2ec8398802b09ac02f8041002a196c0298119042617b471d8c750c5219ec218808785c208ac4034015808200749ad8363001e10a421d8f7b01b2007421c80150d5a4d6c1b1871f087610a47a386691e72190468d841f056e06a4043856d0cf64f1419e809d1449021e1b18429028a0adc21d8f3903d23d1c02393590aee0d244918c6d107a126a020c01d26b605cc1b18d1b0d7e021c42784290876371406e80db043a45ec04e80411441036e21d801d0852371406e84cb04da4f0c9f986e501b503761b0888081b7010400f85a480bf007402f84d1011d017e00e935b00be09ac1d880831ea2087c9ad801d2246014c2f6829712660b6c06cd17b11020104261405fa6b6007402f865b043d017e8868017004243c415b935b003a245422f805f062e3a1206bc653042103263918f548173036c8b7408f8172023a058c0b1001609141238f528163002ca498f4c813f079c792409784da07dc23983350042128ca3e407f8c4e11ca032c29907d5013603284f710ce00740268017012e027c236404d80ca13dc433807f007a013203fc19f03850136433806509ee00040d381b3033e26849fc80b1009901960d681b310ce019413580c880cb123c135820d033e000413c886706de069c8b7856b00c901be0cf806e807b0fac0d981ad000200f482f906504824fe4829403d87d606cc0d68001007a037403f403d87d606cc0d680c90002035c8b1803d0a92036406ec9a10a4d03660c782bb096612d447091711f5a49b409884410c8e002a06bc001060209049fc911e819345848b391550602418a03fd15322ae01fc82f40c3950e113c69540bb828a15ac7bf914f0476445a05bc20d100e4ee43ea8e18816b080c50540b183660db203cc621287d00b626b894b07fa00b4077405180f201448c6856b218102be13782cf14ba0bba018c40d0e1a1924018821105120a54107825e815b0834054c19f04f1028e1068a1680c7018c2198144808310ec02084290ad63caa04ec363013a0daa050c2b70415027e00083ea80870834021409d821a043c0564095943e031404a409b95aa02565218a37060e2902044c089070e0dec5434089951e0dfc53e4081846a3d6203dc10b021a044479140739f4e3c5c7e392e91f2d) (ReplayFast.packedGroup 6 0xe435480290036005c06784550142021c3fd835509a2007a014c19f002a003c01c8063054a104422f861d067a249404a4027833e00e4007801521e2443403a820f000a294c22b8a56802b09d40318039001e005401382a502f2050c1f3840d005247b4457806b083100a60cf8a21086e00ea013c2750f82061a00ac015004309ac0214015a2f6003e13a80390532003c2228021004a00543fa89a118ce4b0c3d0853500a900560078445053200541a38055027e1b7437185350a6e033c06383350052024c4fa401584ea067c010800f088a00e414c82a5002a1fec0e98113004e3abc1f5802d0801009e13a819f007200543fd81d302260f9c74989a50532003c222802100a61d0c0128a21054a00c44fa83350a6a541c9778155033e018c0358419115e00fc8f680271c6e28ca01fc19f142900c603c876d005b059413b40158532003c2228021065e0052012c44505320a9401287f1005a00c401f80538c3a192c757403f84ea1db4318839301d900c631386011d5d00b61a390430dc60842012c2750812111414c89a50ff616741ad87971342342c32583468043003c0128038801f09d40cf80210072003c3e0826d1b22343c3c7800514190086007802100fe0014032400f80c600e41528299001e00b40ee803109c60c2c93e86bf04220804360807a8063067c0ee8039005a003c03182a508220a6406780c700d600a413b8465003a0fac510808905ca00c418a849f145a2bec529808b14b100b60ee8275033e00e43e0808d0202003c1528063082209dc00e80910fea017c014805308ca01c403b8c17005a00fc951405f8532017c067801f09c5024613a80390f8202340808063082209dc00e82a5099e00b2046c00f053200e466986e3010e3a4c029408791ae50ca007c447001e077402940818052328c05281d080a709d40cf8063082200e415289a506b6026c01c82a5010d003e2248447053200e43f880810c56189435b8053018e003c014408980720a9403184110059021e0cf806308220312007c275033e018c01c82a5088e0a6402980c708921044136800f00ea01dc0bc8097077e03ec04a4081833e123c0318411007211243fc86770e2a0204042c01d141902060bc862f032901ee0cf8a29033e348c03587cd12b620ac039c19f1416289c64a8a1280d7067c6ca403980d600e40cf8a1d033e2894031946712ce20ac5098181144d00e60ee806b033e018c5128a1d007201cca3389671056366c5064073833e018c5128a1d142a019444f800504f61f0c143406b833e28aa034c19f143901960cf8a0c80c7067c0514039833e00e201dc19f007501461fd805080bf0a6420e4059841a2d9a02ac2b50ab501463de81b8808f067c02383fb07da2a42023c19f146e0fbc522404596e2144c3638b7325ba1a344938e3323da0e6c74d83d116d100f60cf80bf145500e62118a0a805b067c5168a5714b229341948a528057067c081401d8532004a00ac26307d5004e002862100f20ddc2248013002a087c136813b27f24f7c434819c802b00143108377089201e40cf87c30c56189c13682e106a2096c00a82a507c60c9c388875f016e1334063800f27f2500420f8d1b10360e6200ac0050c420ddc222844904da0d44170800500f21f0c310880723f209d400a801d27f221a41618128803b1bc40cf80050f86189c20f8d1b0352126c1cc820f1a460c0ca008281010900563e182ff050e48549ef841e802700143108377089218ac31380d50232004c170808d04fe0c848fc80148027001431083770232035403c8013088a11240cf862722460a5c193880702de5004969800500f218841bb80130c4e046406a8327100e05bca0085af040200e41fe80ef147e103c980874b021e287a00ac62104da005471d81730516046427285b91da9002e159911a800f042c03d8f89021e3c5a002c26d000a0a64003800b005600b400e820d033e077401e86770cfe011402384e505460d54116803e808f00f433d80070cfe00b400e820d000a002c01580450dca19dc043821e807b0834002802d088e0074005802b000e0a64136833500a6128c022803d09c900b6002800b0056001c165802d0cee19ec33f80470c8610c4170804104561b944034047853204f2016c005001600ac14c802c808310c41a8402d87d60004757402b8ce212349cd82ca8017067c00282990056001c016820d00820fac26e84cd088e11141188351016209b4150804502764fe403b867f27be4e4c1a989af03aa0d3c6c88335078a393c4f883c90ab20f2c0d7831d2986002c034804700a209ec0928a7314f6477c538405183c6032417b4047944a2d1c04f8313010101161a8821e80830d440d9800127f2190a015c20d000a19c4016800700561a8201ec01f27f100ae2468867053200ac8fd819f2a8900ae14c864b0c9212340a9831519a600f443384a50c6600d42b384ab0056032c177800b129608dc2a3805908f900f625293f927be4e4c01a80cb05de00f44038799035500f615289df10ae07740554035833e0342016c007000a0a6413680cf018e00f402086711a160c5466991d30b7216dc19a8345005a4fe403b93df27261ccc04c83d9100d00b614c8cd3062a219c06380cf005a11940148035085e10c412a4035868a16e406380cf100e026401a825505220b840a4862c806b))) (q (ReplayFast.packedGroup 6 0xfbc00f4003801a011400688af23ce1fac5704001802200040ee8003000e1ea43d6878300121bcc0068adb20960af2004c00d00162b2a003c00d0022000c15280010af6077456a801b0ace003c7bb8009000e0054255844513ea46b4019843d118e20dc033805708e50056006825717ca2f841608bda800f083400d801322de0b8411582c90e1e001c02384728013003400880010af6077456a801b001e00247bb4003801a0044000857b03ba2b5400d800f002a3ddc0018009a3c60fac8de81a9035e11343d790cb210a470c0118249052e0022011c141005e016c00d82fd00cd000e0068011000215ec0ee8ad50036003c00181af275e0c7a001c00103ba0054007800300450056008800d0efe2b82001c011041a003400d857b15aa201c0d09085232e3ddc01787b323864ee43b1800326fe452402e823f00ce20c49368015275e46b2011c20d0002201c33880270171003e008801b036612548f1400183ba0004056800f003e0a94006804315aa0094027820d001a2b34008800d0046089456f4025801a00440b086f12385008e0068aca803f0034570400f8022003400080ad0f521e943d6800f15c21bcc152822b069a0f9c008820d0056010c0359025205253dc300400f80220034106800f0f5a1ea48258acc80030044006801f03ba00043d487ad0046009456d800d041a07645664025841a003460c904b1819008e0068019801e1bec569400f801a2b6a000c20d001a02b400081ed0fc2006c23180030526201c00780190df62b6a00cc00d0de6000c60c871d074e009c8de400f841a00347708edf0fc2006c056846305f647044b18717001e1c4493280190d5615bc865817d10aa216448b887915a608347bb805b055647043f088070f8e179c1a184ed00ca12841619149045251ac303923d0d9d007e0ee800d0046179c00f82bc80470034569401f87ea009200dc0110036010c01c401b802200340ee845715a9003600f8035005a00fc008802d006a0134169801f002e006c00680510dfe1cac493927b06850036008803b009a00b401a82d3003e006c10682a500aa016401185390019016601c801080ab1a9c1158c49205d00ee026802d0de60a7411582a500760036575802d001a001402c403b80221e3c01cc437015900b601a804d003e005c00d85e907da00e402f803b054a00b2026c011003e0134030807100aa0a943dc4061809a08340308059054a2bac006c20d001a2dd2030c061041a0704575801d000a024c03f4061841a0a640e0800100262baa028c20d1641013601d8035003e00fe01f820d16ed00ee0088035003e00fc02a838715fd00d6008801f041a2dc402691ed115e1d6457c402da9d62bf2013c06d0d4100961988010803f083400f4021888a0a64977856119a61d0c35f92ae803f0044010801f0f8e2e8413d836716d21b2430683ed1ba6122405388b1116a2cfc5cd895112561f3498180688043004400f87c7041a2da41f683d10912543405388af173647b40318ba700422e7471b8b55004a10da00fcba5003e0b3c5d08035002209ec0138b9d00de50845aa8b690096480c59f402780222da41f682a5174e17ac013833116a9009e008827b07c600ec1528ba70bd6096c1558ba1132a1efc0258405167e2bc41c18c95079a1a34a4a84150a7a22bc45a80270efa1de437a802d294252b443e85b504323814126805103fa096201dcba1006b2c9c01d806e803f08345d28073003e2da45d08061006901ce5ce801116d20f3c0fd806e803f2da400f8035806a01be1528ba6806b00445d0860d116a24ac457802d0a722bc496e80050d962e2a00fc60d115e0f3c134806f054a2e9c00891e7053207eca1c80a90de6007c01684630a72248c66993af046200d42238a4e802307740088bc715ba2e8c038801b23d62f341528bce808b0fbc570400d808a0032038c90d001901b60cf80ae80d7045c0064069895a0032032c11b0019018e0cf829a80c3113c006405f81060032011c275004501564f2800c800f001c0064053833e5392026c15f00190126030800c808f067c0694041833e234a01fd207001900f6775800c807751dc006403990b60032018ce33001900b613a8dc680534c44006402781be003200dc0e50019006613a85ba802f142400640158c7e1102008c20d16e50036106819f142e067c0068a26801f1adc388400d83ba067c512800d14360064008800f04f500460cf8019082200540238a25001a286c4c58a290f7e004450983cd036d00460cf8a0b002e005414380108033067c00a8a2a802f067c00a8a0b033e28945158a11287a259c415952a802b00540cf8411001a286c5128427016900560cf8a25001a286c5098073079a22c44a88e2d054a28a2008c19f142a0df4515803d07c1003ea268a1c801b067c006800f00c6004420881dd01090046020804c801b09ac0ee80110086067c031841100720a940068a20802300543538159033e018c0078039002209ec034807d002a1a9c20885ed04d6007c047800900320bac139820500da55142374015800200460cf803900c6104451082a503ba003621b800c801f09d401c87c1001e0054353802700222144440856f0ff60eac1db83b9000205642f680dd054d004600b801b0002005c00780108037003c1358104802f0054007804904ea005400785ed004e) (q (ReplayFast.packedGroup 3 0x2b7c00d800b0e561cb437986c9045609ec12d82dd158619f400980050f224f22005c00d0022098456d4009801a004456d8ad3002e014c020800904c20834006829915b6001c56f872d0d7e1b2413d80810126007456140098006000402c820506790006006801115b62b4c00b802b158e002425c829900524e2c0004009801a001c56f8daf125d001e1528003841a0034566800d0022001c00f83ef00062b6c56980490f56106a003c00d003e0fbc45791e703622b6a001c00d041a2b3400f800d0032000c003801f0fd6258c4468011001a001c20c839f08360df400f8181006e25045648acb00962b1c01e8ad2800f) (ReplayFast.packedGroup 2 0x1dd041a00345668011001a001c56d8adf128200041308030800300340088ad1000e2b7c0008929125e2544415893b15aa09ac00d802102d6106c1c18ac880030044006800300022b6c569801700120a6416980590e561bcc1158ac30f1e0012004c00d041a00240018001081a2b6c5698017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36641 : (runProg 6 (evenMask 217) (s36641,get4 s36641 0) p36641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h99 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3300 128),Z7099,(R u1 Z3 1)⟩,⟨Z904,(R Z4662 u124 124),Z904,Z904⟩,⟨(R u93 Z1582 93),Z5247,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),Z6132,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z157,Z3527,Z7267,Z157⟩,⟨Z1124,(R Z4841 u103 103),Z1124,Z1124⟩,⟨Z1834,(R Z5381 u84 84),Z1834,Z1834⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u103 103),Z3769,Z7527,(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2036,(R Z5627 u103 103),Z2036,Z2036⟩,⟨Z2801,Z6692,Z2801,Z2801⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4135 u14 14) u78 78),(R Z7685 u24 24),(R Z537 u12 12)⟩,⟨Z1424,(R (R Z5152 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u44 Z2250 44),(R Z5849 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3006,Z6875,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,Z7131,(R u65 Z25 65)⟩,⟨Z957,(R (R Z4762 u14 14) u78 78),Z957,Z957⟩,⟨(R u128 Z1641 128),Z5292,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2508 113),Z6210,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3586,Z7321,(R u1 Z206 1)⟩,⟨Z1143,Z4875,Z1143,Z1143⟩,⟨(R u45 Z1873 45),(R Z5411 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6484 u24 24),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z386,Z3820,(R Z7570 u24 24),Z386⟩,⟨Z1342,(R (R Z5104 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2067,(R Z5690 u124 124),Z2067,Z2067⟩,⟨Z2846,Z6742,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4167 u14 14) u78 78),Z7723,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1471 29),(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5960,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),(R Z6959 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,Z7183,(R u65 Z62 65)⟩,⟨Z998,(R Z4781 u124 124),Z998,Z998⟩,⟨Z1736,(R Z5314 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3635,Z7343,Z270⟩,⟨Z1180,Z4903,Z1180,Z1180⟩,⟨Z1946,Z5527,Z1946,Z1946⟩,⟨Z2738,Z6540,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z408 1),Z3855,Z7606,(R u1 Z408 1)⟩,⟨Z1368,(R (R Z5120 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2136,(R Z5734 u120 120),Z2136,Z2136⟩,⟨Z2942,Z6807,Z2942,Z2942⟩⟩,⟨⟨Z724,(R Z4222 u103 103),Z7813,Z724⟩,⟨(R u93 Z1495 93),(R (R (R Z5184 u14 14) u78 78) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6000,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7014,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7228 u24 24),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z4810 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1763 u97 97),(R (R Z5355 u84 84) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z303,Z3726,(R Z7502 u24 24),Z303⟩,⟨Z1230,(R (R Z5072 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1972,Z5575,Z1972,Z1972⟩,⟨Z2778,Z6624,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z488 76),Z3883,(R Z7644 u24 24),(R u76 Z488 76)⟩,⟨Z1403,(R (R Z5136 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z5800,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,Z6833,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4378,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z6056 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,Z7060,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R Z3313 u124 124) 128),Z7105,(R u1 Z7 1)⟩,⟨Z926,(R Z4714 u120 120),Z926,Z926⟩,⟨(R u93 Z1592 93),(R Z5255 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z6150,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z164,Z3536,Z7280,Z164⟩,⟨Z1131,Z4847,Z1131,Z1131⟩,⟨(R u44 Z1838 44),(R Z5388 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2644,(R Z6452 u24 24),Z2644,Z2644⟩⟩,⟨⟨Z353,Z3793,Z7541,Z353⟩,⟨Z1307,(R (R Z5092 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2040,Z5645,Z2040,Z2040⟩,⟨Z2810,Z6718,Z2810,Z2810⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4143 u14 14) u78 78),Z7693,(R u76 Z543 76)⟩,⟨(R Z1434 u12 12),(R (R Z5156 u14 14) u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u44 Z2259 44),(R Z5867 u124 124),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3020,Z6899,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3337,Z7149,(R (R u65 Z34 65) u97 97)⟩,⟨Z962,(R (R Z4766 u14 14) u78 78),Z962,Z962⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5297,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2514 113),Z6220,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z7327,(R u65 Z227 65)⟩,⟨Z1147,(R Z4881 u103 103),Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5415 u84 84) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6496,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z3827,(R Z7576 u24 24),(R u80 Z390 80)⟩,⟨Z1347,(R (R Z5108 u14 14) u78 78),Z1347,Z1347⟩,⟨(R (R Z2079 u103 103) u120 120),Z5701,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6769,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R (R Z4173 u14 14) u78 78) u120 120),Z7743,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),(R Z6971 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,Z7205,(R u65 Z66 65)⟩,⟨Z1005,(R Z4786 u84 84),Z1005,Z1005⟩,⟨Z1751,(R Z5329 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z6356 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3672,Z7358,Z285⟩,⟨Z1184,(R (R Z5060 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1951,(R Z5548 u124 124),Z1951,Z1951⟩,⟨Z2749,Z6552,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7610,(R u65 Z440 65)⟩,⟨Z1380,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1380,Z1380⟩,⟨(R u44 Z2151 44),(R (R Z5747 u120 120) u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2952,Z6813,Z2952,Z2952⟩⟩,⟨⟨(R Z745 u16 16),(R Z4262 u84 84),Z7835,(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,Z7029,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7235 u24 24),(R u65 Z117 65)⟩,⟨Z1095,(R Z4823 u124 124),Z1095,Z1095⟩,⟨(R u99 Z1811 99),(R (R Z5359 u84 84) u120 120),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z3733,(R Z7508 u24 24),Z314⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1976,(R Z5584 u124 124),Z1976,Z1976⟩,⟨(R Z2782 u120 120),Z6660,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z3978 u14 14) u78 78),(R Z7662 u24 24),(R u76 Z500 76)⟩,⟨Z1408,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2196 44),(R Z5813 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2992,Z6842,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4454 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5214 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6070,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3232 u64 64),Z7066,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7112 u24 24),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),(R (R Z4754 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,(R Z5269 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6178,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3543,Z7307,(R u76 Z172 76)⟩,⟨Z1135,Z4858,Z1135,Z1135⟩,⟨(R u99 Z1850 99),(R (R Z5396 u84 84) u103 103),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2648,(R Z6464 u24 24),Z2648,Z2648⟩⟩,⟨⟨Z366,Z3799,Z7552,Z366⟩,⟨Z1323,(R (R Z5096 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2045,(R Z5660 u124 124),Z2045,Z2045⟩,⟨(R (R Z2834 u103 103) u120 120),Z6725,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4154 u14 14) u78 78),Z7707,(R u76 Z547 76)⟩,⟨Z1440,(R (R Z5160 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5874,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3038,Z6911,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7161,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4770,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5304 u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6246 u24 24),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z244,Z3615,(R Z7332 u24 24),Z244⟩,⟨Z1167,Z4887,Z1167,Z1167⟩,⟨Z1935,Z5425,Z1935,Z1935⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3833,Z7583,(R u80 Z394 80)⟩,⟨Z1353,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6794 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4179 u14 14) u78 78) u124 124),Z7756,(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5980,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R Z6978 u24 24),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,Z7213,(R u65 Z70 65)⟩,⟨(R Z1015 u24 24),(R (R Z4791 u84 84) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1755,(R (R Z5337 u84 84) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6370,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z7489 u24 24),(R Z294 u78 78)⟩,⟨Z1193,(R (R Z5064 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1962,(R Z5559 u103 103),Z1962,Z1962⟩,⟨Z2756,Z6606,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7625,(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5128 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2170,(R Z5785 u120 120),Z2170,Z2170⟩,⟨Z2962,(R Z6821 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4297 u84 84) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),(R Z7041 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3498,Z7243,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1112,Z4827,Z1112,Z1112⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5366 u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6420,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z321,Z3758,Z7514,Z321⟩,⟨Z1254,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1254,Z1254⟩,⟨(R Z2000 u35 35),Z5599,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R Z2786 u120 120),Z6674,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,Z4014,(R Z7673 u24 24),Z512⟩,⟨Z1412,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1412,Z1412⟩,⟨(R u99 Z2232 99),(R (R Z5824 u103 103) u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2996 u124 124),Z6858,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5224,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3242 128),Z7085,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z7118,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4758 u14 14) u78 78),Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5288 u103 103) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z6190,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3574,Z7312,(R u76 Z185 76)⟩,⟨Z1139,(R Z4865 u124 124),Z1139,Z1139⟩,⟨Z1857,(R Z5401 u84 84),Z1857,Z1857⟩,⟨Z2652,(R Z6476 u24 24),Z2652,Z2652⟩⟩,⟨⟨Z380,Z3813,Z7559,Z380⟩,⟨Z1330,(R (R Z5100 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2049,(R Z5672 u103 103),Z2049,Z2049⟩,⟨(R (R Z2838 u103 103) u120 120),Z6734,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z556,(R (R (R Z4159 u14 14) u78 78) u103 103),Z7718,Z556⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5164 u14 14) u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z5938,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3044,(R Z6947 u24 24),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R Z7176 u24 24),(R u1 Z42 1)⟩,⟨Z991,Z4775,Z991,Z991⟩,⟨Z1712,(R Z5309 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6272,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z259,Z3619,(R Z7338 u24 24),Z259⟩,⟨(R Z1173 u24 24),(R (R Z4898 u120 120) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1941,(R Z5490 u120 120),Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z398,Z3847,Z7592,Z398⟩,⟨Z1357,(R (R Z5116 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R Z5725 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4187 u14 14) u78 78),Z7803,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5988,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6987,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3428,Z7219,(R u1 Z89 1)⟩,⟨Z1065,(R Z4797 u84 84),Z1065,Z1065⟩,⟨(R Z1759 u97 97),(R Z5347 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3691,Z7495,(R Z298 u78 78)⟩,⟨Z1198,(R (R Z5068 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1967,(R Z5564 u103 103),Z1967,Z1967⟩,⟨Z2768,Z6614,Z2768,Z2768⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3878,(R Z7638 u24 24),(R (R Z481 u12 12) u14 14)⟩,⟨Z1395,(R (R Z5132 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2182,(R (R Z5793 u103 103) u124 124),Z2182,Z2182⟩,⟨Z2970,(R Z6826 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4306 u84 84),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5198 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6036,Z2382,Z2382⟩,⟨(R u128 Z3199 128),Z7055,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7251,Z141⟩,⟨(R Z1118 u24 24),Z4836,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,(R Z5375 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3763,Z7520,Z340⟩,⟨(R u29 Z1267 29),(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,Z5606,Z2032,Z2032⟩,⟨Z2793,Z6681,Z2793,Z2793⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z7678 u24 24),(R Z533 u12 12)⟩,⟨Z1417,(R (R Z5148 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u44 Z2243 44),(R (R Z5835 u103 103) u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3000,Z6869,Z3000,Z3000⟩⟩,⟨⟨Z883,(R Z4538 u120 120),Z883,Z883⟩,⟨(R u29 Z1568 29),Z5233,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6118,Z2435,Z2435⟩,⟨(R u128 Z3246 128),Z7093,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3306 128),Z7101,(R u1 Z4 1)⟩,⟨Z906,(R Z4682 u124 124),Z906,Z906⟩,⟨(R u93 Z1583 93),(R Z5250 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6138,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z160,Z3528,Z7269,Z160⟩,⟨Z1125,Z4842,Z1125,Z1125⟩,⟨(R u44 Z1835 44),(R (R Z5382 u84 84) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2639,(R Z6449 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R Z350 u103 103),Z3771,Z7528,(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2037,(R (R Z5628 u103 103) u120 120),Z2037,Z2037⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4138 u14 14) u78 78),Z7689,(R u76 Z539 76)⟩,⟨Z1426,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1426,Z1426⟩,⟨(R u44 Z2253 44),(R (R Z5863 u120 120) u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3009,Z6876,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3328,Z7133,(R u65 Z26 65)⟩,⟨Z958,(R (R Z4763 u14 14) u78 78),Z958,Z958⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5294 u120 120),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3587,Z7322,(R u1 Z207 1)⟩,⟨Z1144,(R Z4876 u103 103),Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R (R (R Z5412 u84 84) u120 120) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6486 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z387 80),Z3823,(R Z7572 u24 24),(R u80 Z387 80)⟩,⟨Z1343,(R (R Z5105 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2069,(R Z5698 u120 120),Z2069,Z2069⟩,⟨Z2852,Z6746,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4169 u14 14) u78 78),Z7725,(R u76 Z593 76)⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5169 u14 14) u78 78) u103 103) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,Z6961,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,Z7202,(R u65 Z63 65)⟩,⟨Z999,Z4782,Z999,Z999⟩,⟨Z1737,(R Z5318 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3637,Z7354,Z276⟩,⟨Z1181,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1181,Z1181⟩,⟨Z1947,(R Z5529 u124 124),Z1947,Z1947⟩,⟨Z2743,Z6546,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z420 1),Z3856,Z7607,(R u1 Z420 1)⟩,⟨Z1369,(R (R Z5121 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u44 Z2138 44),(R Z5735 u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2946,Z6808,Z2946,Z2946⟩⟩,⟨⟨Z741,Z4234,Z7815,Z741⟩,⟨(R u93 Z1496 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7022,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R Z7230 u24 24),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4812,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1799 99),(R Z5356 u84 84),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2577 49),(R Z6402 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3729,(R Z7504 u24 24),Z308⟩,⟨Z1241,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1241,Z1241⟩,⟨Z1973,(R Z5578 u124 124),Z1973,Z1973⟩,⟨Z2779,Z6654,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z489 76),Z3884,(R Z7646 u24 24),(R u76 Z489 76)⟩,⟨Z1404,(R (R Z5137 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2187,(R Z5807 u120 120),Z2187,Z2187⟩,⟨Z2989,Z6834,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4402,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5205 u84 84) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6058,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3228,Z7062,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3314 u120 120) 128),(R Z7107 u24 24),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4751 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5257,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3538,Z7281,(R Z165 u12 12)⟩,⟨Z1132,Z4850,Z1132,Z1132⟩,⟨(R u99 Z1845 99),(R (R Z5392 u84 84) u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2645,(R Z6454 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z354,Z3794,Z7542,Z354⟩,⟨Z1315,(R (R Z5093 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2042,Z5653,Z2042,Z2042⟩,⟨Z2812,(R Z6719 u24 24),Z2812,Z2812⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4146 u14 14) u78 78),Z7694,(R u76 Z544 76)⟩,⟨(R Z1437 u12 12),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5868,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3021,Z6904,Z3021,Z3021⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7150,Z35⟩,⟨Z979,(R (R Z4767 u14 14) u78 78),Z979,Z979⟩,⟨(R u80 Z1649 80),(R Z5300 u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),Z6224,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7328,(R u65 Z232 65)⟩,⟨Z1148,(R Z4882 u103 103),Z1148,Z1148⟩,⟨Z1924,Z5421,Z1924,Z1924⟩,⟨Z2681,Z6502,Z2681,Z2681⟩⟩,⟨⟨Z391,Z3829,Z7578,Z391⟩,⟨Z1348,(R (R Z5109 u14 14) u78 78),Z1348,Z1348⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5702 u120 120) u124 124),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6773,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4174 u14 14) u78 78) u120 120),Z7745,(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R Z6974 u24 24),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,Z7207,(R u65 Z67 65)⟩,⟨Z1009,(R Z4787 u84 84),Z1009,Z1009⟩,⟨Z1752,(R Z5330 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3675,Z7375,Z286⟩,⟨Z1186,(R (R Z5061 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1956,(R Z5551 u103 103),Z1956,Z1956⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z7618,(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5125 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u44 Z2152 44),(R Z5750 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2958,Z6815,Z2958,Z2958⟩⟩,⟨⟨(R Z746 u16 16),(R Z4266 u84 84),Z7840,(R Z746 u16 16)⟩,⟨Z1500,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),Z7037,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3493,Z7238,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1101,Z4824,Z1101,Z1101⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z5360 u84 84) u124 124),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u49 Z2590 49),Z6410,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z315,Z3739,(R Z7509 u24 24),Z315⟩,⟨(R Z1251 u120 120),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1987,Z5588,Z1987,Z1987⟩,⟨(R Z2783 u120 120),Z6662,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z3979 u14 14) u78 78),(R Z7663 u24 24),(R u76 Z501 76)⟩,⟨Z1409,(R (R Z5141 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u44 Z2199 44),(R (R Z5819 u103 103) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2993 u124 124),Z6843,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4458 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6072,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),Z7082,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3318,(R Z7114 u24 24),(R u1 Z14 1)⟩,⟨(R Z932 u84 84),(R (R Z4755 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5277 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3563,(R Z7308 u24 24),(R u76 Z176 76)⟩,⟨Z1136,(R Z4860 u103 103),Z1136,Z1136⟩,⟨(R u99 Z1851 99),(R Z5398 u84 84),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2649,(R Z6470 u24 24),Z2649,Z2649⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3800,Z7553,(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,(R (R Z5097 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2046,(R Z5664 u103 103),Z2046,Z2046⟩,⟨(R Z2835 u120 120),Z6726,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4155 u14 14) u78 78),Z7708,(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2297 45),(R Z5907 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z6912,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z7165,(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4771,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5305,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6250,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3616,(R Z7333 u24 24),Z247⟩,⟨(R Z1169 u24 24),Z4888,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5432,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z395,Z3842,Z7585,Z395⟩,⟨Z1354,(R (R Z5113 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R Z5714 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,Z6795,Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4182 u14 14) u78 78),Z7757,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z5982 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3068 44),(R Z6979 u24 24),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R Z7215 u24 24),(R u65 Z71 65)⟩,⟨Z1042,(R Z4792 u84 84),Z1042,Z1042⟩,⟨Z1756,(R Z5339 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6372,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3684,Z7490,(R Z295 u78 78)⟩,⟨Z1195,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1195,Z1195⟩,⟨Z1963,(R Z5561 u103 103),Z1963,Z1963⟩,⟨Z2757,Z6608,Z2757,Z2757⟩⟩,⟨⟨Z455,Z3875,(R Z7633 u24 24),Z455⟩,⟨Z1391,(R (R Z5129 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2171,(R Z5787 u124 124),Z2171,Z2171⟩,⟨Z2965,(R Z6823 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4298 u84 84) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),(R Z5194 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6022,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3195 128),Z7042,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z7244,(R u65 Z128 65)⟩,⟨Z1114,(R Z4830 u103 103),Z1114,Z1114⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z5370 u84 84) u124 124),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z3759,Z7516,Z323⟩,⟨(R u29 Z1255 29),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R Z5600 u103 103),Z2001,Z2001⟩,⟨Z2787,Z6676,Z2787,Z2787⟩⟩,⟨⟨Z524,Z4015,(R Z7674 u24 24),Z524⟩,⟨Z1413,(R (R (R Z5145 u14 14) u78 78) u124 124),Z1413,Z1413⟩,⟨(R u99 Z2233 99),(R (R Z5828 u103 103) u120 120),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2997,Z6859,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4502 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5230,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z6084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3243 128),Z7087,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z7120,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4759 u14 14) u78 78),Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5289 u103 103) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6192,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3575,Z7314,(R Z190 u84 84)⟩,⟨Z1140,(R Z4868 u103 103),Z1140,Z1140⟩,⟨Z1860,(R (R Z5405 u84 84) u124 124),Z1860,Z1860⟩,⟨Z2653,(R Z6478 u24 24),Z2653,Z2653⟩⟩,⟨⟨(R u80 Z381 80),Z3814,Z7562,(R u80 Z381 80)⟩,⟨Z1335,(R (R Z5101 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2050,(R Z5682 u103 103),Z2050,Z2050⟩,⟨(R Z2839 u103 103),Z6735,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z557,(R (R Z4162 u14 14) u78 78),Z7719,Z557⟩,⟨(R u29 Z1468 29),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z5954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,Z6949,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,Z7178,(R u1 Z43 1)⟩,⟨Z992,(R Z4776 u103 103),Z992,Z992⟩,⟨Z1733,(R Z5310 u124 124),Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6274,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3620,(R Z7339 u24 24),Z263⟩,⟨Z1175,(R Z4900 u120 120),Z1175,Z1175⟩,⟨Z1942,(R (R Z5503 u120 120) u124 124),Z1942,Z1942⟩,⟨(R u113 Z2726 113),Z6524,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3848,Z7593,(R u80 Z399 80)⟩,⟨Z1358,(R (R Z5117 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4190 u84 84),Z7805,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5990,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6995,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z7221,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4798 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1760 u97 97),(R (R Z5349 u84 84) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2558 113),Z6384,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3694,Z7496,(R Z299 u78 78)⟩,⟨Z1199,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1199,Z1199⟩,⟨Z1968,(R Z5569 u124 124),Z1968,Z1968⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3879,(R Z7639 u24 24),(R (R Z482 u12 12) u14 14)⟩,⟨Z1396,(R (R Z5133 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R Z5795 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2972,(R Z6827 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4311 u84 84),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5199 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6046,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3200 128),(R Z7056 u24 24),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z147,Z3506,Z7252,Z147⟩,⟨(R Z1119 u24 24),Z4837,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,(R Z5376 u84 84),Z1831,Z1831⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6436,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z343,Z3764,Z7523,Z343⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,(R Z5614 u124 124),Z2033,Z2033⟩,⟨Z2795,Z6682,Z2795,Z2795⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4130 u14 14) u78 78),(R Z7680 u24 24),(R Z534 u12 12)⟩,⟨Z1418,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1418,Z1418⟩,⟨(R u44 Z2245 44),(R (R Z5836 u103 103) u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3003,Z6870,Z3003,Z3003⟩⟩,⟨⟨Z894,(R Z4539 u120 120),Z894,Z894⟩,⟨(R u29 Z1569 29),Z5240,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6120,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R Z7095 u24 24),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7102,(R u1 Z5 1)⟩,⟨Z907,Z4706,Z907,Z907⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6146,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z162 u12 12),Z3531,Z7270,(R Z162 u12 12)⟩,⟨Z1127,Z4844,Z1127,Z1127⟩,⟨(R u44 Z1836 44),(R Z5383 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2640,(R Z6450 u24 24),Z2640,Z2640⟩⟩,⟨⟨(R Z351 u103 103),Z3773,Z7529,(R Z351 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2038,(R (R Z5629 u103 103) u124 124),Z2038,Z2038⟩,⟨Z2807,Z6704,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4139 u14 14) u78 78),Z7691,(R u76 Z541 76)⟩,⟨Z1428,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1428,Z1428⟩,⟨(R u44 Z2254 44),(R Z5865 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3012,(R Z6889 u24 24),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,Z7146,(R u65 Z28 65)⟩,⟨Z959,(R (R (R Z4764 u14 14) u78 78) u120 120),Z959,Z959⟩,⟨Z1643,(R Z5295 u124 124),Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7324,(R u65 Z221 65)⟩,⟨Z1145,(R (R Z4879 u103 103) u120 120),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R (R Z5413 u84 84) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6488 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u80 Z388 80),Z3825,(R Z7574 u24 24),(R u80 Z388 80)⟩,⟨Z1344,(R (R Z5106 u14 14) u78 78),Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5699 u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2861 u64 64),(R Z6752 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4170 u14 14) u78 78),Z7730,(R u76 Z594 76)⟩,⟨(R u29 Z1475 29),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),Z6963,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R Z7203 u24 24),(R u65 Z64 65)⟩,⟨Z1003,Z4783,Z1003,Z1003⟩,⟨Z1749,(R (R Z5319 u84 84) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3639,Z7356,Z277⟩,⟨Z1182,(R (R Z5058 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1948,(R Z5534 u103 103),Z1948,Z1948⟩,⟨Z2747,Z6548,Z2747,Z2747⟩⟩,⟨⟨(R u1 Z421 1),Z3857,Z7608,(R u1 Z421 1)⟩,⟨Z1370,(R (R Z5122 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2145,(R Z5740 u124 124),Z2145,Z2145⟩,⟨Z2947,Z6810,Z2947,Z2947⟩⟩,⟨⟨Z742,(R Z4238 u120 120),Z7833,Z742⟩,⟨(R u93 Z1497 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6008,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7024,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z7232 u24 24),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),(R Z4818 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1800 99),(R Z5357 u84 84),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2579 49),(R Z6404 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3730,(R Z7506 u24 24),Z309⟩,⟨(R Z1248 u84 84),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1974,Z5579,Z1974,Z1974⟩,⟨Z2780,Z6656,Z2780,Z2780⟩⟩,⟨⟨Z495,Z3885,(R Z7648 u24 24),Z495⟩,⟨Z1406,(R (R Z5138 u14 14) u78 78),Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R Z5808 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2990,Z6836,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z823 80),Z4422,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1552 u78 78),(R Z5206 u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),Z6060,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3229,Z7064,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z7108 u24 24),(R u1 Z10 1)⟩,⟨Z929,(R (R (R Z4752 u14 14) u78 78) u84 84),Z929,Z929⟩,⟨(R u93 Z1594 93),(R Z5260 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),Z6160,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3540,Z7284,(R Z166 u12 12)⟩,⟨Z1133,(R Z4851 u103 103),Z1133,Z1133⟩,⟨(R u99 Z1847 99),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2646,(R Z6456 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z357,Z3795,Z7543,Z357⟩,⟨Z1321,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1321,Z1321⟩,⟨Z2043,Z5656,Z2043,Z2043⟩,⟨Z2828,Z6720,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4147 u14 14) u78 78),Z7695,(R u76 Z545 76)⟩,⟨(R Z1438 u12 12),(R (R Z5158 u14 14) u78 78),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5869 u120 120) u124 124),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3023,(R Z6905 u24 24),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z7158,(R u1 Z36 1)⟩,⟨Z980,(R Z4768 u84 84),Z980,Z980⟩,⟨(R u128 Z1650 128),Z5302,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2517 113),Z6242,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,Z7329,(R u65 Z233 65)⟩,⟨Z1160,(R Z4885 u120 120),Z1160,Z1160⟩,⟨Z1930,Z5422,Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6504,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3830,Z7580,Z392⟩,⟨Z1349,(R (R Z5110 u14 14) u78 78),Z1349,Z1349⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5705 u124 124),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6774,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4175 u14 14) u78 78) u120 120),Z7746,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3062 44),(R Z6976 u24 24),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7209,(R u65 Z68 65)⟩,⟨(R Z1011 u24 24),(R Z4788 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1753,(R Z5333 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3677,Z7383,Z289⟩,⟨Z1190,(R (R Z5062 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1957,(R Z5555 u120 120),Z1957,Z1957⟩,⟨Z2754,Z6560,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7620,(R u65 Z446 65)⟩,⟨Z1383,(R (R Z5126 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2156,(R (R Z5764 u103 103) u120 120),Z2156,Z2156⟩,⟨Z2959,(R Z6818 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R Z747 u16 16),(R Z4275 u84 84),Z7844,(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z7039,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7240,(R u65 Z125 65)⟩,⟨Z1102,Z4825,Z1102,Z1102⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5361 u84 84),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3750,(R Z7510 u24 24),Z318⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5078 u14 14) u78 78) u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z1998 u35 35),Z5593,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2784 u120 120),Z6664,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z505,(R Z3986 u84 84),(R Z7664 u24 24),Z505⟩,⟨Z1410,(R (R Z5142 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u99 Z2229 99),(R (R Z5820 u103 103) u124 124),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2994 u124 124),Z6846,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4459 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5219 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2407,Z6078,Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R Z7083 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R Z7115 u24 24),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z4756 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5282 u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6184,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,Z3564,Z7309,Z180⟩,⟨Z1137,Z4861,Z1137,Z1137⟩,⟨(R u99 Z1854 99),(R (R Z5399 u84 84) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2650,(R Z6472 u24 24),Z2650,Z2650⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3810,Z7554,(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1328,Z1328⟩,⟨Z2047,(R Z5669 u124 124),Z2047,Z2047⟩,⟨(R (R Z2836 u103 103) u120 120),Z6727,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z551,(R (R (R Z4157 u14 14) u78 78) u103 103),Z7709,Z551⟩,⟨(R u76 Z1445 76),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2299 45),Z5922,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,Z6913,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7174,(R u1 Z40 1)⟩,⟨(R Z986 u84 84),Z4772,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5307 u120 120) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z250,Z3617,(R Z7335 u24 24),Z250⟩,⟨(R Z1171 u24 24),(R Z4891 u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,Z5441,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3843,Z7589,(R u80 Z396 80)⟩,⟨Z1355,(R (R Z5114 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R Z5717 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z6796,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4183 u14 14) u78 78),Z7760,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z5984 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3072 44),Z6982,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨Z87,Z3424,Z7216,Z87⟩,⟨(R u29 Z1044 29),(R (R Z4795 u84 84) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1757,(R Z5340 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z6378,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3686,Z7491,Z296⟩,⟨Z1196,(R (R Z5066 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1964,(R (R Z5562 u103 103) u120 120),Z1964,Z1964⟩,⟨Z2758,Z6610,Z2758,Z2758⟩⟩,⟨⟨Z459,Z3876,(R Z7635 u24 24),Z459⟩,⟨Z1393,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1393,Z1393⟩,⟨Z2179,(R Z5791 u103 103),Z2179,Z2179⟩,⟨Z2968,(R Z6824 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4299 u84 84) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),(R Z5196 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6024,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3197 128),Z7048,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3501,Z7245,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1116 u24 24),Z4831,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,(R Z5373 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z3761,Z7518,Z329⟩,⟨(R u29 Z1260 29),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2002 u35 35),Z5603,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2789,Z6678,Z2789,Z2789⟩⟩,⟨⟨Z528,(R (R Z4122 u14 14) u78 78),(R Z7675 u24 24),Z528⟩,⟨Z1414,(R (R Z5146 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u99 Z2235 99),(R (R Z5829 u103 103) u124 124),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2998 u124 124),Z6860,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4522 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5231 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3244 128),Z7089,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7122,(R u65 Z22 65)⟩,⟨Z953,(R (R (R Z4760 u14 14) u78 78) u103 103),Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5290 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3581,Z7318,Z194⟩,⟨Z1141,(R Z4872 u120 120),Z1141,Z1141⟩,⟨(R Z1870 u108 108),(R (R Z5408 u84 84) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2654,(R Z6480 u24 24),Z2654,Z2654⟩⟩,⟨⟨Z382,Z3816,(R Z7567 u24 24),Z382⟩,⟨Z1337,(R (R Z5102 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2051,(R (R Z5684 u103 103) u124 124),Z2051,Z2051⟩,⟨Z2841,(R Z6736 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z558,(R (R Z4163 u14 14) u78 78),Z7720,Z558⟩,⟨(R u29 Z1469 29),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6951,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7180,(R u1 Z44 1)⟩,⟨Z993,Z4777,Z993,Z993⟩,⟨Z1734,(R Z5311 u124 124),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6276,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3632,(R Z7340 u24 24),(R Z268 u14 14)⟩,⟨Z1177,(R Z4901 u124 124),Z1177,Z1177⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨Z2731,Z6528,Z2731,Z2731⟩⟩,⟨⟨Z402,Z3850,Z7594,Z402⟩,⟨Z1359,(R (R Z5118 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R Z5729 u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4198,Z7806,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7010,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7222,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z4805 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1761 u97 97),(R Z5350 u84 84),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2574,Z6388,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3710,Z7498,Z300⟩,⟨Z1200,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1200,Z1200⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨Z2770,Z6620,Z2770,Z2770⟩⟩,⟨⟨(R Z483 u12 12),Z3880,(R Z7640 u24 24),(R Z483 u12 12)⟩,⟨Z1400,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R Z5798 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,Z6829,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4318,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5201 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2384 45),Z6052,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3202,Z7057,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z148,Z3512,Z7253,Z148⟩,⟨(R Z1121 u24 24),Z4838,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1832 44),(R (R Z5379 u84 84) u124 124),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z3765,Z7525,Z347⟩,⟨(R u93 Z1286 93),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2034,(R Z5617 u103 103),Z2034,Z2034⟩,⟨Z2796,Z6683,Z2796,Z2796⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4131 u14 14) u78 78),(R Z7682 u24 24),(R Z535 u12 12)⟩,⟨Z1420,(R (R Z5150 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u44 Z2247 44),(R (R Z5847 u120 120) u124 124),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3004,Z6871,Z3004,Z3004⟩⟩,⟨⟨Z898,(R Z4630 u103 103),Z898,Z898⟩,⟨(R u93 Z1580 93),(R Z5244 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 Z2469 128),(R Z6122 u24 24),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3293 128),Z7096,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7103,(R u1 Z6 1)⟩,⟨Z908,(R (R Z4711 u120 120) u124 124),Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z5254 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3534,Z7278,(R Z163 u12 12)⟩,⟨Z1128,(R Z4846 u124 124),Z1128,Z1128⟩,⟨Z1837,(R (R Z5386 u84 84) u120 120),Z1837,Z1837⟩,⟨Z2642,(R Z6451 u24 24),Z2642,Z2642⟩⟩,⟨⟨(R Z352 u103 103),Z3774,Z7540,(R Z352 u103 103)⟩,⟨Z1304,(R (R Z5091 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2039,(R Z5644 u124 124),Z2039,Z2039⟩,⟨Z2809,Z6717,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4142 u14 14) u78 78),Z7692,(R u76 Z542 76)⟩,⟨Z1431,(R (R Z5155 u14 14) u78 78),Z1431,Z1431⟩,⟨(R u44 Z2256 44),(R Z5866 u124 124),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,Z7148,(R u65 Z29 65)⟩,⟨Z960,(R (R (R Z4765 u14 14) u78 78) u124 124),Z960,Z960⟩,⟨(R u80 Z1646 80),Z5296,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z7326,(R u65 Z226 65)⟩,⟨Z1146,(R (R Z4880 u103 103) u124 124),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R (R Z5414 u84 84) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6494,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z389,Z3826,(R Z7575 u24 24),Z389⟩,⟨Z1346,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1346,Z1346⟩,⟨(R Z2078 u103 103),Z5700,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6759,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4171 u14 14) u78 78),Z7742,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1477 29),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5966,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,Z6969,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,Z7204,(R u65 Z65 65)⟩,⟨Z1004,(R Z4785 u84 84),Z1004,Z1004⟩,⟨Z1750,(R Z5320 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z6354 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3641,Z7357,Z283⟩,⟨Z1183,(R (R Z5059 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1950,Z5542,Z1950,Z1950⟩,⟨Z2748,Z6550,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7609,(R u65 Z434 65)⟩,⟨Z1378,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1378,Z1378⟩,⟨(R u44 Z2150 44),(R Z5744 u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2950,Z6812,Z2950,Z2950⟩⟩,⟨⟨Z743,(R Z4254 u84 84),Z7834,Z743⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5187 u14 14) u78 78) u120 120) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6010,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z7025,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R Z7234 u24 24),(R u65 Z116 65)⟩,⟨Z1091,(R Z4822 u120 120),Z1091,Z1091⟩,⟨(R u99 Z1801 99),(R Z5358 u84 84),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2586 49),Z6406,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z310,Z3732,(R Z7507 u24 24),Z310⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,(R (R Z5581 u120 120) u124 124),Z1975,Z1975⟩,⟨(R Z2781 u120 120),Z6658,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z499 76),Z3886,(R Z7661 u24 24),(R u76 Z499 76)⟩,⟨Z1407,(R (R Z5139 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2189,(R (R Z5811 u120 120) u124 124),Z2189,Z2189⟩,⟨Z2991,Z6840,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4450,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1553,(R Z5207 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z6064,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3231,Z7065,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z7110 u24 24),(R u1 Z11 1)⟩,⟨(R Z930 u84 84),(R (R Z4753 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5265 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),Z6164,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3542,Z7285,(R Z167 u12 12)⟩,⟨Z1134,(R Z4856 u124 124),Z1134,Z1134⟩,⟨(R u99 Z1848 99),(R (R (R Z5394 u84 84) u103 103) u124 124),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2647,(R Z6462 u24 24),Z2647,Z2647⟩⟩,⟨⟨Z360,Z3797,Z7544,Z360⟩,⟨Z1322,(R (R Z5095 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2831,Z6723,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4151 u14 14) u78 78),Z7706,(R u76 Z546 76)⟩,⟨(R Z1439 u12 12),(R (R Z5159 u14 14) u78 78),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5870 u120 120) u124 124),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3037,Z6906,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7159,(R u1 Z37 1)⟩,⟨Z981,Z4769,Z981,Z981⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5303 u120 120),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2519 113),Z6244,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7330,(R u65 Z239 65)⟩,⟨Z1165,(R Z4886 u124 124),Z1165,Z1165⟩,⟨Z1931,Z5424,Z1931,Z1931⟩,⟨(R u49 Z2694 49),Z6510,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3832,Z7582,(R u80 Z393 80)⟩,⟨Z1351,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1351,Z1351⟩,⟨Z2083,(R Z5706 u124 124),Z2083,Z2083⟩,⟨Z2893,Z6793,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4178 u14 14) u78 78) u124 124),Z7754,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5978,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3066 44),(R Z6977 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7210,(R u65 Z69 65)⟩,⟨(R Z1014 u24 24),(R Z4790 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1754,(R (R Z5336 u84 84) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3679,Z7390,Z292⟩,⟨Z1191,(R (R Z5063 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1961,(R Z5556 u124 124),Z1961,Z1961⟩,⟨Z2755,Z6564,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z7621,(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5127 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2161,(R (R Z5765 u103 103) u124 124),Z2161,Z2161⟩,⟨Z2961,(R Z6819 u24 24),Z2961,Z2961⟩⟩,⟨⟨(R Z748 u16 16),(R Z4278 u84 84),Z7846,(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6018,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z7040,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7242,(R u65 Z126 65)⟩,⟨Z1105,Z4826,Z1105,Z1105⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5362 u84 84),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 Z2603 113),Z6418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3756,Z7512,Z320⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5079 u14 14) u78 78) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z1999 u35 35),Z5598,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2785,Z6668,Z2785,Z2785⟩⟩,⟨⟨(R Z510 u78 78),Z4013,(R Z7665 u24 24),(R Z510 u78 78)⟩,⟨Z1411,(R (R Z5143 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u99 Z2230 99),(R Z5823 u103 103),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2995 u124 124),Z6857,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4462,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5221,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6080,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z7084,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R Z7116 u24 24),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4757 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5287 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),(R Z6186 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3572,Z7310,(R u76 Z182 76)⟩,⟨Z1138,(R Z4864 u120 120),Z1138,Z1138⟩,⟨Z1856,(R (R Z5400 u84 84) u124 124),Z1856,Z1856⟩,⟨Z2651,(R Z6474 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3811,Z7555,(R (R Z379 u16 16) u24 24)⟩,⟨Z1329,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1329,Z1329⟩,⟨Z2048,Z5671,Z2048,Z2048⟩,⟨(R (R Z2837 u103 103) u120 120),Z6729,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z554,(R (R (R Z4158 u14 14) u78 78) u103 103),Z7710,Z554⟩,⟨(R u76 Z1451 76),(R (R Z5163 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2300 45),Z5935,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3043,Z6915,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7175,(R u1 Z41 1)⟩,⟨Z988,Z4773,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5308 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6270,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z257,Z3618,(R Z7337 u24 24),Z257⟩,⟨(R Z1172 u24 24),(R Z4895 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,(R Z5478 u124 124),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6518,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3845,Z7591,(R u80 Z397 80)⟩,⟨Z1356,(R (R Z5115 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R Z5721 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6798,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,(R (R Z4186 u14 14) u78 78),Z7761,Z618⟩,⟨(R u93 Z1490 93),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5986,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),Z6984,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7217,Z88⟩,⟨(R u29 Z1057 29),(R (R Z4796 u84 84) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1758,(R Z5345 u84 84),Z1758,Z1758⟩,⟨(R u113 Z2556 113),Z6380,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3688,Z7493,(R Z297 u78 78)⟩,⟨Z1197,(R (R Z5067 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1966,(R (R Z5563 u103 103) u124 124),Z1966,Z1966⟩,⟨Z2760,Z6612,Z2760,Z2760⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3877,(R Z7637 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨Z1394,(R (R Z5131 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2180,(R (R Z5792 u103 103) u120 120),Z2180,Z2180⟩,⟨Z2969,(R Z6825 u24 24),Z2969,Z2969⟩⟩,⟨⟨Z776,(R (R Z4302 u84 84) u124 124),Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5197 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),Z6030,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3198 128),Z7054,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3503,Z7249,(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1117 u24 24),(R Z4835 u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1829 44),(R (R Z5374 u84 84) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6430,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z332,Z3762,Z7519,Z332⟩,⟨(R u29 Z1266 29),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,(R Z5605 u124 124),Z2030,Z2030⟩,⟨Z2790,Z6680,Z2790,Z2790⟩⟩,⟨⟨Z531,(R (R Z4123 u14 14) u78 78),(R Z7676 u24 24),Z531⟩,⟨Z1415,(R (R Z5147 u14 14) u78 78),Z1415,Z1415⟩,⟨(R Z2238 u108 108),(R (R (R Z5832 u103 103) u120 120) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z6861,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5232 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6096,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3245 128),Z7092,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7126,(R u65 Z24 65)⟩,⟨Z954,(R (R Z4761 u14 14) u78 78),Z954,Z954⟩,⟨Z1637,(R Z5291 u103 103),Z1637,Z1637⟩,⟨(R u113 Z2507 113),Z6204,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3585,(R Z7320 u24 24),(R u1 Z195 1)⟩,⟨Z1142,(R Z4873 u124 124),Z1142,Z1142⟩,⟨Z1871,(R (R Z5409 u84 84) u124 124),Z1871,Z1871⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6482 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z385,Z3818,(R Z7568 u24 24),Z385⟩,⟨Z1341,(R (R Z5103 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2053,(R Z5689 u120 120),Z2053,Z2053⟩,⟨Z2843,Z6737,Z2843,Z2843⟩⟩,⟨⟨Z564,(R (R Z4166 u14 14) u78 78),Z7721,Z564⟩,⟨(R u29 Z1470 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5958,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6953,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,Z7182,(R u1 Z45 1)⟩,⟨Z997,(R Z4780 u120 120),Z997,Z997⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3633,(R Z7341 u24 24),(R Z269 u14 14)⟩,⟨Z1179,(R Z4902 u124 124),Z1179,Z1179⟩,⟨Z1945,Z5522,Z1945,Z1945⟩,⟨Z2734,Z6538,Z2734,Z2734⟩⟩,⟨⟨Z406,Z3854,Z7595,Z406⟩,⟨Z1360,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1360,Z1360⟩,⟨(R Z2133 u97 97),Z5732,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2939 113),(R Z6806 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4210,Z7810,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5998,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7013,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R Z7227 u24 24),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u97 97),(R Z5353 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2575,Z6392,Z2575,Z2575⟩⟩,⟨⟨Z302,Z3725,(R Z7501 u24 24),Z302⟩,⟨Z1229,(R (R Z5071 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1971,(R Z5573 u120 120),Z1971,Z1971⟩,⟨Z2777,Z6622,Z2777,Z2777⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3881,(R Z7641 u24 24),(R (R Z485 u12 12) u14 14)⟩,⟨Z1401,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R Z5799 u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,Z6831,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4334,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5203 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z6054 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z153,Z3521,Z7266,Z153⟩,⟨Z1122,Z4840,Z1122,Z1122⟩,⟨(R u44 Z1833 44),(R Z5380 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6440,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3767,Z7526,(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,Z5623,Z2035,Z2035⟩,⟨Z2797,Z6684,Z2797,Z2797⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4134 u14 14) u78 78),(R Z7683 u24 24),(R Z536 u12 12)⟩,⟨Z1422,(R (R Z5151 u14 14) u78 78),Z1422,Z1422⟩,⟨(R u44 Z2248 44),(R Z5848 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3005,Z6872,Z3005,Z3005⟩⟩,⟨⟨Z901,Z4650,Z901,Z901⟩,⟨(R u93 Z1581 93),Z5245,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6126,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3294 128),Z7097,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36641 ok36641)
